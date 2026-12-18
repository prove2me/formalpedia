-- Prove2me | Theorems.hex_b7.hex_00.Thm_DaycareSiblings_rol_bounds
-- name    : DaycareSiblings.rol_bounds
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:20.210284+00:00
-- url     : https://prove2.me/theorems/b7000726-e9d9-5e37-a680-2bdd983c0b66
-- title:
--   Section 6.3 — the siblings' ROLs bound the probability that both children prefer d to d′ (corrected: upper bound needs null child-level ties inside the event)
-- statement:
--   Let probabilities be taken under the law given the observed household and facility characteristics. The child utilities $u_{c,d}$ of equation (1) depend on $\nu_f\sim N(0,I_2)$, and the ROLs $L_c,L_{c'}$ are random. Suppose Assumption 3 holds for both children at every outcome. Let
--   $$p^{dd'}_f=\Pr\big(u_{c,d}-\kappa d_{f,d}\ge u_{c,d'}-\kappa d_{f,d'},\ u_{c',d}-\kappa d_{f,d}\ge u_{c',d'}-\kappa d_{f,d'}\big).$$
--   Then for facilities $d,d'$:
--   - **(lower bound)** $\Pr(d\succ_{L_c}d',\ d\succ_{L_{c'}}d')\le p^{dd'}_f$;
--   - **(upper bound)** $p^{dd'}_f\le1-\Pr(d'\succ_{L_c}d\text{ or }d'\succ_{L_{c'}}d)$, provided that, when $d\ne d'$ are both licensed, the event of $p^{dd'}_f$ meets a child-level tie with probability zero: $\Pr(u_{c,d}-\kappa d_{f,d}=u_{c,d'}-\kappa d_{f,d'},\ u_{c',d}-\kappa d_{f,d}\ge u_{c',d'}-\kappa d_{f,d'})=0$ and the same with $c,c'$ exchanged.
--
--   The tie condition holds, for instance, when $\sigma_i(X_{d,i}-X_{d',i})\ne0$ for some $i$.
--
--   Differences from the source:
--   - correction: the upper bound unconditionally → the upper bound under: d ≠ d′ both licensed → Pr(tie for c, c′ weakly prefers d) = 0 and Pr(tie for c′, c weakly prefers d) = 0; the lower bound unconditionally; reason: there is no child-level shock, so if Σ(X_d − X_{d′}) = 0 and the deterministic parts coincide, ties are sure, p^{dd′}_f = 1, and the upper bound fails whenever an ROL ranks d′ above d with positive probability (DISPROOF.md §3); the bound holds for every report law satisfying Assumption 3 exactly when the p-event meets a tie with probability zero (on such a tie the ROL may rank d′ above d), and trivially when d or d′ is unlicensed, so the premise excludes only the counterexample cases
--   - reading: probabilities conditional on observed household and facility characteristics → an arbitrary probability measure P (the conditional law), under which ν_f ∼ N(0, I₂) and, where used, the tuple shocks are i.i.d. standard Gumbel and independent of ν_f; reason: each conditional law given the observables is such a probability measure, and the model's distributional assumptions hold under it
--   - generalization: parameters ϑ under the paper's normalizations (α_0 = 0, pooled age effects for ages four and five, common α_d within kindergartens and within nonlicensed daycares) → arbitrary real parameters (Params D k, any number k of household covariates); reason: the bounds hold for every parameter value; the normalized parameters are a special case
--   - reading: Assumption 3 holds → ∀ ω, Assumption3 for child c with L_c ω and for child c′ with L_{c′} ω; reason: the assumption restricts every realization of reports and utilities
--   - encoding: reports L_c, L_{c′}, m_f as random variables → measurable maps into List D (discrete σ-algebra) and ProcessingRule, with every realized L a valid ROL (distinct licensed facilities, length ≤ 10); reason: this is what a random report is; ROL validity is the paper's definition of an ROL (p. 16, p. 38)
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Sibling-ROL bounds (Section 6.3), p. 22

import Mathlib
import Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility
import Definitions.hex_df.hex_8c.Def_DaycareSiblings_UtilityModel
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

/-!
# Sibling-ROL bounds (Section 6.3)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Sibling-ROL bounds (Section 6.3), p. 22 (PDF 23):
"Under Assumption 3, the reported ROLs bound the probability that both children prefer `d` to `d′`.
Define `p^{dd′}_f(ϑ) = Pr_ϑ(u_{c,d} − κd_{f,d} ≥ u_{c,d′} − κd_{f,d′}, u_{c′,d} − κd_{f,d} ≥ u_{c′,d′} − κd_{f,d′})`.
The observable reports imply
`Pr(d ≻_{L_c} d′, d ≻_{L_{c′}} d′) ≤ p^{dd′}_f(ϑ) ≤ 1 − Pr(d′ ≻_{L_c} d or d′ ≻_{L_{c′}} d)`."
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **Sibling-ROL bounds** (Section 6.3, p. 22).

`P` is the law given the observed household and facility characteristics; the child utilities
`u_{c,d}` of equation (1) depend on `ν_f ∼ N(0, I₂)`. The ROLs `L_c, L_{c′}` are random. If
Assumption 3 holds for both children at every outcome, then for facilities `d, d′`
* (lower bound) `Pr(d ≻_{L_c} d′, d ≻_{L_{c′}} d′) ≤ p^{dd′}_f`;
* (upper bound) `p^{dd′}_f ≤ 1 − Pr(d′ ≻_{L_c} d or d′ ≻_{L_{c′}} d)`, provided, when `d ≠ d′` are
  both licensed, the event `p^{dd′}_f` meets a child-level tie with probability zero: both
  `Pr(u_{c,d} − κd_{f,d} = u_{c,d′} − κd_{f,d′}, u_{c′,d} − κd_{f,d} ≥ u_{c′,d′} − κd_{f,d′}) = 0` and the
  same with `c, c′` exchanged (correction: there is no child-level shock, so ties can have positive
  probability, and on a tie inside the `p`-event Assumption 3 lets the ROL rank `d′` above `d`). -/
theorem rol_bounds {Ω D : Type*} [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    {k : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Params D k) (E : Environment D) (fam : TwoChildFamily D k E) (licensed : Set D)
    (ν : Ω → Fin 2 → ℝ) (hνmeas : Measurable ν) (hνlaw : P.map ν = stdNormal2)
    (L₁ L₂ : Ω → List D)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hROL : ∀ ω, IsROL licensed (L₁ ω) ∧ IsROL licensed (L₂ ω))
    (hA3 : ∀ ω, Assumption3 (childNetUtility θ E fam.hh fam.child₁ (ν ω)) (L₁ ω) ∧
      Assumption3 (childNetUtility θ E fam.hh fam.child₂ (ν ω)) (L₂ ω))
    (d d' : D) :
    P {ω | RankedAbove (L₁ ω) d d' ∧ RankedAbove (L₂ ω) d d'} ≤
      P {ω | childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₁ (ν ω) d ∧
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₂ (ν ω) d} ∧
    ((d ≠ d' → d ∈ licensed → d' ∈ licensed →
        P {ω | childNetUtility θ E fam.hh fam.child₁ (ν ω) d =
            childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ∧
          childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ≤
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d} = 0 ∧
        P {ω | childNetUtility θ E fam.hh fam.child₂ (ν ω) d =
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ∧
          childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ≤
            childNetUtility θ E fam.hh fam.child₁ (ν ω) d} = 0) →
      P {ω | childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₁ (ν ω) d ∧
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₂ (ν ω) d} ≤
        1 - P {ω | RankedAbove (L₁ ω) d' d ∨ RankedAbove (L₂ ω) d' d}) := by sorry

end DaycareSiblings
