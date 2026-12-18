-- Prove2me | Theorems.hex_6b.hex_c6.Thm_DaycareSiblings_rol_moments
-- name    : DaycareSiblings.rol_moments
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:17.209388+00:00
-- url     : https://prove2.me/theorems/6bc63cfa-1d72-506a-aaad-6010a508fd1f
-- title:
--   Section 6.3 — unconditional moment inequalities from the ROL bounds (corrected: upper moment needs null ties inside the event)
-- statement:
--   Let $\mathcal G$ be the σ-algebra of the observed household and facility characteristics. The two children $c,c'$ of a family have measurable random child-level terms $w_c(d)=u_{c,d}-\kappa d_{f,d}$ and $w_{c'}(d)$, and random ROLs satisfying Assumption 3 at every outcome. Let $p^{dd'}_f=\Pr(w_c(d)\ge w_c(d'),\ w_{c'}(d)\ge w_{c'}(d')\mid\mathcal G)$. Then for facilities $d,d'$ and every instrument vector $h$ with nonnegative, bounded, $\mathcal G$-measurable components, each component satisfies:
--   - $\mathbb E\big[h\,\{p^{dd'}_f-\mathbb 1\{d\succ_{L_c}d',\ d\succ_{L_{c'}}d'\}\}\big]\ge0$;
--   - $\mathbb E\big[h\,\{1-\mathbb 1\{d'\succ_{L_c}d\text{ or }d'\succ_{L_{c'}}d\}-p^{dd'}_f\}\big]\ge0$, provided that, when $d\ne d'$ are both licensed, $\Pr(w_c(d)=w_c(d'),\ w_{c'}(d)\ge w_{c'}(d'))=0$ and $\Pr(w_{c'}(d)=w_{c'}(d'),\ w_c(d)\ge w_c(d'))=0$.
--
--   Differences from the source:
--   - correction: the upper moment inequality unconditionally → the upper moment inequality under: d ≠ d′ both licensed → Pr(w_c tie, w_{c′}(d) ≥ w_{c′}(d′)) = 0 and Pr(w_{c′} tie, w_c(d) ≥ w_c(d′)) = 0; the lower one unconditionally; reason: same root cause as the Section 6.3 upper bound: no child-level shock, so ties can be sure (DISPROOF.md §3); the inequality holds for all such reports and instruments exactly when the p-event meets a tie with probability zero, so only the counterexample cases are excluded
--   - generalization: child-level terms u_{c,d} − κ d_{f,d} of equation (1) → arbitrary measurable random functions w₁, w₂ : Ω → D → ℝ; reason: the derivation uses only Assumption 3 and null ties; (1) with random characteristics is an instance
--   - reading: a nonnegative instrument vector h^{dd′}_f of observed household characteristics; p a probability conditional on those characteristics; inequalities componentwise → a sub-σ-algebra 𝒢 of observables; p = P[𝟙_A | 𝒢]; h : Ω → ι → ℝ with each component 𝒢-measurable, nonnegative and bounded; the conclusion for every component i; reason: the paper's instruments are bounded (indicators, ages divided by five, divided by counts), which makes every expectation finite
--   - encoding: reports L_c, L_{c′}, m_f as random variables → measurable maps into List D (discrete σ-algebra) and ProcessingRule, with every realized L a valid ROL (distinct licensed facilities, length ≤ 10); reason: this is what a random report is; ROL validity is the paper's definition of an ROL (p. 16, p. 38)
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, ROL moment inequalities (Section 6.3), p. 23

import Mathlib
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

/-!
# ROL moment inequalities (Section 6.3)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, ROL moment inequalities (Section 6.3), p. 23
(PDF 24): "Using the instruments introduced in Section 6.2, these probability bounds yield the
unconditional moment inequalities
`𝔼[h^{dd′}_f {p^{dd′}_f(ϑ) − 𝕀{d ≻_{L_c} d′, d ≻_{L_{c′}} d′}}] ≥ 0`, and
`𝔼[h^{dd′}_f {1 − 𝕀{d′ ≻_{L_c} d or d′ ≻_{L_{c′}} d} − p^{dd′}_f(ϑ)}] ≥ 0`."
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **ROL moment inequalities** (Section 6.3, p. 23).

On a probability space `(Ω, P)` let `𝒢` be the σ-algebra of the observed household and facility
characteristics. The two children `c, c′` of a family have random child-level comparison terms
`w₁ d = u_{c,d} − κ d_{f,d}` and `w₂ d = u_{c′,d} − κ d_{f,d}` (measurable), and random ROLs
`L_c, L_{c′}` (lists of distinct licensed facilities) satisfying Assumption 3 at every outcome. Let
`p^{dd′}_f = Pr(w₁ d ≥ w₁ d′, w₂ d ≥ w₂ d′ | 𝒢)`. Then for facilities `d, d′` and every instrument
vector `h` of nonnegative, bounded, `𝒢`-measurable components, for every component `i`:
* `𝔼[h_i (p^{dd′}_f − 𝕀{d ≻_{L_c} d′, d ≻_{L_{c′}} d′})] ≥ 0`;
* `𝔼[h_i (1 − 𝕀{d′ ≻_{L_c} d or d′ ≻_{L_{c′}} d} − p^{dd′}_f)] ≥ 0`, provided, when `d ≠ d′` are both
  licensed, `Pr(w₁ d = w₁ d′, w₂ d ≥ w₂ d′) = 0` and `Pr(w₂ d = w₂ d′, w₁ d ≥ w₁ d′) = 0`, i.e. the event
  of `p^{dd′}_f` meets a child-level tie with probability zero (correction). -/
theorem rol_moments {Ω D ι : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (licensed : Set D)
    (w₁ w₂ : Ω → D → ℝ) (hw₁ : ∀ d, Measurable (fun ω => w₁ ω d))
    (hw₂ : ∀ d, Measurable (fun ω => w₂ ω d))
    (L₁ L₂ : Ω → List D)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hROL : ∀ ω, IsROL licensed (L₁ ω) ∧ IsROL licensed (L₂ ω))
    (hA3 : ∀ ω, Assumption3 (w₁ ω) (L₁ ω) ∧ Assumption3 (w₂ ω) (L₂ ω))
    (d d' : D)
    (h : Ω → ι → ℝ) (hhmeas : ∀ i, Measurable[𝒢] (fun ω => h ω i))
    (hhnonneg : ∀ ω i, 0 ≤ h ω i) (hhbdd : ∀ i, ∃ C : ℝ, ∀ ω, h ω i ≤ C) :
    (∀ i, 0 ≤ ∫ ω, h ω i *
      ((P[Set.indicator {ω | w₁ ω d' ≤ w₁ ω d ∧ w₂ ω d' ≤ w₂ ω d} (fun _ => (1 : ℝ)) | 𝒢]) ω -
        Set.indicator {ω | RankedAbove (L₁ ω) d d' ∧ RankedAbove (L₂ ω) d d'}
          (fun _ => (1 : ℝ)) ω) ∂P) ∧
    ((d ≠ d' → d ∈ licensed → d' ∈ licensed →
        P {ω | w₁ ω d = w₁ ω d' ∧ w₂ ω d' ≤ w₂ ω d} = 0 ∧
        P {ω | w₂ ω d = w₂ ω d' ∧ w₁ ω d' ≤ w₁ ω d} = 0) →
      ∀ i, 0 ≤ ∫ ω, h ω i *
        (1 - Set.indicator {ω | RankedAbove (L₁ ω) d' d ∨ RankedAbove (L₂ ω) d' d}
              (fun _ => (1 : ℝ)) ω -
          (P[Set.indicator {ω | w₁ ω d' ≤ w₁ ω d ∧ w₂ ω d' ≤ w₂ ω d} (fun _ => (1 : ℝ)) | 𝒢]) ω)
        ∂P) := by sorry

end DaycareSiblings
