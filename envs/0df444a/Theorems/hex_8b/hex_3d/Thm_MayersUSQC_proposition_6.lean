-- Prove2me | Theorems.hex_8b.hex_3d.Thm_MayersUSQC_proposition_6
-- name    : MayersUSQC.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:46.073962+00:00
-- url     : https://prove2.me/theorems/8b3d9c8d-e2fb-5a7f-a648-171755ece001
-- title:
--   Proposition 6 (corrected: $n\ge n^{\min}$ in the hypothesis) — replacing a random $\mathbf n$ by $n^{\min}$ in probabilistic implications
-- statement:
--   Let $\xi$ be a nonincreasing real function on the positive integers and $\mathcal N(1),\mathcal N(2),\dots$ events with $\mathcal N(l')\Rightarrow\mathcal N(l)$ whenever $l'\ge l$. Let $\mathbf n$ be a random positive integer, $n^{\min}>0$ an integer, and $\mathcal P_T$ an event such that $\mathcal P_T\Rightarrow_{\xi(n)|\mathbf n=n}\mathcal N(n)$ for every $n\ge n^{\min}$. Let $\mathcal X$ be the event $\mathbf n\ge n^{\min}$. Then $\mathcal P_T\wedge\mathcal X\Rightarrow_{\xi(n^{\min})}\mathcal N(n^{\min})$.
--
--   Differences from the source:
--   - correction: for every n > n^min → for every n ≥ n^min; reason: the event 𝒳 is n ≥ n^min and the proof (p. 405) sums the hypothesis over n ≥ n^min; with ">" the statement is false: n ≡ n^min surely, 𝒩(l) = ∅ for all l, 𝒫_T certain, ξ ≡ 0 satisfy the hypothesis vacuously while Pr(𝒫_T ∧ 𝒳 ∧ ¬𝒩(n^min)) = 1 > 0 (DISPROOF.md). Excluded cases: none beyond the hypothesis at n = n^min
--   - reading: Pr(𝒫_T ∧ ¬𝒩(n) | n = n) ≤ ξ(n) (Definition 2) → Mathlib's conditional probability; when Pr(n = n) = 0 the hypothesis reads 0 ≤ ξ(n); reason: the paper leaves the conditional undefined on a null event; with the product form Pr(𝒫_T ∧ n = n ∧ ¬𝒩(n)) ≤ ξ(n) Pr(n = n) instead, the statement would fail for ξ < 0 (MODERATION_NOTES.md)
--   - generalization: a fixed protocol (finite outcome space) → an arbitrary probability space; the level sets {n = k} measurable; reason: a finite space with all subsets measurable is a special case
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 6, p. 404

import Mathlib
import Definitions.hex_49.hex_d1.Def_MayersUSQC_ProbImp

open MeasureTheory ProbabilityTheory

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 6 (p. 404), corrected (`n ≥ n^min` in
the hypothesis): consider a fixed protocol (a probability space). Let `ξ` be a nonincreasing real
function on the positive integers, and `𝒩(1), 𝒩(2), …` events with `𝒩(l′) ⇒ 𝒩(l)` whenever
`l′ ≥ l`. Let `n` be a random positive integer, `n^min > 0` a fixed integer and `𝒫_T` an event with
`𝒫_T ⇒_{ξ(n)|n = n} 𝒩(n)` for every `n ≥ n^min`. Let `𝒳` be the event `n ≥ n^min`. Then
`𝒫_T ∧ 𝒳 ⇒_{ξ(n^min)} 𝒩(n^min)`. -/
theorem proposition_6 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ+ → ℝ) (hξ : Antitone ξ) (Nev : ℕ+ → Set Ω) (hN : ∀ l l' : ℕ+, l ≤ l' → Nev l' ⊆ Nev l)
    (n : Ω → ℕ+) (hn : ∀ k : ℕ+, MeasurableSet {ω | n ω = k}) (nmin : ℕ+) (PT : Set Ω)
    (h : ∀ k : ℕ+, nmin ≤ k → CondProbImp μ (ξ k) {ω | n ω = k} PT (Nev k)) :
    ProbImp μ (ξ nmin) (PT ∩ {ω | nmin ≤ n ω}) (Nev nmin) := by sorry

end MayersUSQC
