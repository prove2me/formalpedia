-- Prove2me | Theorems.hex_b9.hex_7e.Thm_MultiQHT_theorem_3_1
-- name    : MultiQHT.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:12.000192+00:00
-- url     : https://prove2.me/theorems/b97e5697-8e57-5b23-869c-a35b680672e0
-- title:
--   Theorem 3.1 — pairwise bound $\mathrm{Err}^\star(A_1,\dots,A_M)\le4\sum_{i<j}\mathrm{Err}^\star(P^{ij},Q^{ij})$ and the multiple Chernoff bound $4(M-1)e^{-nC(\rho_1,\dots,\rho_M)}$
-- statement:
--   Let $A_1,\dots,A_M$ be positive semidefinite trace-class operators on a separable, possibly infinite-dimensional Hilbert space. For each pair, let $(P^{ij},Q^{ij})$ be the Nussbaum–Szkoła distributions of $(A_i,A_j)$. Then (24):
--   $$\mathrm{Err}^\star(A_1,\dots,A_M)\le4\sum_{1\le i<j\le M}\mathrm{Err}^\star(P^{ij},Q^{ij}).$$
--   The middle term $4\sum_{i<j}\mathrm{Err}^\star(P^{ij},Q^{ij})$ is in turn at most
--   - $8\sum_{i<j}\mathrm{Err}^\star(A_i,A_j)$, and
--   - $4\sum_{i<j}\operatorname{Tr}[A_i^{1-s_{ij}}A_j^{s_{ij}}]$, for all $s_{ij}\in(0,1)$.
--
--   Moreover (25), for density operators $\rho_i$, priors $p_i$ and every number of copies $n$:
--   $$\mathrm{Err}^\star(p_1\rho_1^{\otimes n},\dots,p_M\rho_M^{\otimes n})\le4(M-1)e^{-nC(\rho_1,\dots,\rho_M)},$$
--   where $C(\rho_1,\dots,\rho_M)=\min_{i\ne j}\sup_{\alpha\in(0,1)}-\log\operatorname{Tr}[\rho_i^\alpha\rho_j^{1-\alpha}]\in[0,+\infty]$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: Nussbaum–Szkoła distributions (P^{ij}, Q^{ij}) of each pair from spectral decompositions → P^{ij} = nsP (a i) (u i) (u j), Q^{ij} = nsQ (u i) (a j) (u j) for arbitrary complete orthonormal eigenbases u i of A_i, all indexed by one type ι, the statement holding for every choice; reason: all Hilbert bases of H have the same cardinality, so any family of eigenbases can be indexed by one type; the Nussbaum–Szkoła quantities do not depend on the choice
--   - encoding: Err⋆(P^{ij}, Q^{ij}) → Σ_{(k,l)} min(P^{ij}(k,l), Q^{ij}(k,l)) = Tr[P^{ij} ∧ Q^{ij}]; reason: the paper's own identity on p. 9 (Holevo–Helstrom (17) for commuting diagonal operators)
--   - encoding: ∀ s_ij ∈ (0,1) → ∀ s : Fin M → Fin M → ℝ with s i j ∈ (0,1) for every pair i < j; reason: one parameter per pair; same instances
--   - generalization: quantum ensemble (p_i, ρ_i) with priors p_i ∈ (0,1) (Section 1) → p_i ≥ 0 with Σ_i p_i = 1; reason: covers every ensemble of the paper; the proof uses only Σ_{i<j}(p_i + p_j) = M − 1 (57)
--   - encoding: e^{−nC(ρ_1,…,ρ_M)} with C ∈ [0, +∞] → EReal.exp(−(n · C)) ∈ [0, ∞] with C = multiChernoff ρ in EReal, Err⋆ coerced to ℝ≥0∞ and 4(M − 1) computed in ℝ≥0∞; reason: C = +∞ for orthogonal states gives e^{−∞} = 0 for n ≥ 1, and n · C = 0 for n = 0; same values
--   - encoding: ρ_i^{⊗n} for any number of copies n → n = k + 1 copies via the published HayashiHoeffding.opTensorPow (ρ i) k on tensorPow H k, and n = 0 copies as the operator 1 on ℂ; reason: the published tensor power starts at one copy; the zero-copy case is the one-dimensional space with ρ^{⊗0} = 1; every n ∈ ℕ is covered
-- source:
--   arXiv:2606.06246v1, Theorem 3.1, p. 6

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_1a.hex_73.Def_HayashiHoeffding_opTensorPow
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Definitions.hex_a8.hex_bc.Def_MultiQHT_Divergences

open QAlgorithms.Papers.Independent.Next46.P02 QChernoff.Trace
open scoped ENNReal

/-!
Theorem 3.1 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 6 (pairwise bound), on a
separable, possibly infinite-dimensional complex Hilbert space `H`.

* `A_1, …, A_M` are positive semidefinite trace-class operators; `u i`, `a i` is an arbitrary
  complete orthonormal eigenbasis of `A_i` (all indexed by one type `ι`, which loses nothing: all
  Hilbert bases of `H` have the same cardinality). The Nussbaum–Szkoła distributions of the pair
  `(A_i, A_j)` are `P^{ij} = nsP (a i) (u i) (u j)`, `Q^{ij} = nsQ (u i) (a j) (u j)`, and
  `Err⋆(P^{ij}, Q^{ij}) = Tr[P^{ij} ∧ Q^{ij}] = classicalMinErr P^{ij} Q^{ij}` (Holevo–Helstrom (17)
  for commuting diagonal operators, as on p. 9).
* (25): `ρ^{⊗n}` is the Hilbert tensor power; `n = k + 1` copies use the published
  `HayashiHoeffding.opTensorPow ρ k`, and `n = 0` copies the one-dimensional space `ℂ` with
  `ρ^{⊗0} = 1`. `e^{−nC}` is `EReal.exp (−(n · C)) ∈ [0, ∞]` with `C ∈ [0, +∞]`
  (`e^{−n·∞} = 0` for `n ≥ 1`, `e^{−0·C} = 1`).
-/

namespace MultiQHT

/-- Theorem 3.1. (24): `Err⋆(A_1, …, A_M) ≤ 4 Σ_{i<j} Err⋆(P^{ij}, Q^{ij})`, and
`4 Σ_{i<j} Err⋆(P^{ij}, Q^{ij})` is at most `8 Σ_{i<j} Err⋆(A_i, A_j)` and at most
`4 Σ_{i<j} Tr[A_i^{1−s_ij} A_j^{s_ij}]` for all `s_ij ∈ (0, 1)`.
(25): for density operators `ρ_i`, priors `p_i` and every number of copies `n`,
`Err⋆(p_1 ρ_1^{⊗n}, …, p_M ρ_M^{⊗n}) ≤ 4(M − 1) e^{−n C(ρ_1, …, ρ_M)}`. -/
theorem theorem_3_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : ℕ}
    (A : Fin M → H →L[ℂ] H) (hA : ∀ i, 0 ≤ A i) (hAtr : ∀ i, IsModulusTraceClass (A i))
    {ι : Type*} (u : Fin M → HilbertBasis ι ℂ H) (a : Fin M → ι → ℝ)
    (hu : ∀ i, IsEigenbasis (A i) (u i) (a i)) :
    -- (24), first inequality
    errStar A ≤ 4 * ∑ ij ∈ pairsLT M,
        classicalMinErr (nsP (a ij.1) (u ij.1) (u ij.2)) (nsQ (u ij.1) (a ij.2) (u ij.2)) ∧
    -- (24), upper branch
    4 * ∑ ij ∈ pairsLT M,
        classicalMinErr (nsP (a ij.1) (u ij.1) (u ij.2)) (nsQ (u ij.1) (a ij.2) (u ij.2)) ≤
      8 * ∑ ij ∈ pairsLT M, errStar ![A ij.1, A ij.2] ∧
    -- (24), lower branch, for every choice of `s_ij ∈ (0, 1)`
    (∀ s : Fin M → Fin M → ℝ, (∀ ij ∈ pairsLT M, s ij.1 ij.2 ∈ Set.Ioo (0 : ℝ) 1) →
      4 * ∑ ij ∈ pairsLT M,
          classicalMinErr (nsP (a ij.1) (u ij.1) (u ij.2)) (nsQ (u ij.1) (a ij.2) (u ij.2)) ≤
        4 * ∑ ij ∈ pairsLT M,
          (basisOperatorTrace (qPow (A ij.1) (1 - s ij.1 ij.2) * qPow (A ij.2) (s ij.1 ij.2))).re) ∧
    -- (25), for every ensemble `(p_i, ρ_i)` and every number of copies `n`
    (∀ (ρ : Fin M → H →L[ℂ] H), (∀ i, HayashiHoeffding.IsDensityOp (ρ i)) →
      ∀ (p : Fin M → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        ENNReal.ofReal (errStar (fun i => (p i : ℂ) • (1 : ℂ →L[ℂ] ℂ))) ≤
            4 * ((M : ℝ≥0∞) - 1) * EReal.exp (-(((0 : ℕ) : EReal) * multiChernoff ρ)) ∧
          ∀ k : ℕ,
            ENNReal.ofReal (errStar (fun i => (p i : ℂ) • HayashiHoeffding.opTensorPow (ρ i) k)) ≤
              4 * ((M : ℝ≥0∞) - 1) * EReal.exp (-(((k + 1 : ℕ) : EReal) * multiChernoff ρ))) := by sorry

end MultiQHT
