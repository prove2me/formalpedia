-- Prove2me | Theorems.hex_4c.hex_43.Thm_ZhangCMISelfComm_classical_example
-- name    : ZhangCMISelfComm.classical_example
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:38.338697+00:00
-- url     : https://prove2.me/theorems/4c43181c-7948-56a1-8c9a-4749af7a42d2
-- title:
--   Section 3 (classical example) — $[M,M^\dagger]=0$ does not imply $I(A:C|B)_\rho=0$
-- statement:
--   Let $p=\{p_{ijk}\}$ be any joint probability distribution on finite index sets, $\rho_{ABC}=\sum_{i,j,k}p_{ijk}|ijk\rangle\langle ijk|$, and $M$ as in Theorem 2.1. Then:
--
--   1. $MM^\dagger=M^\dagger M=\sum_{i,j,k}\frac{p_{ij}p_{jk}}{p_j}|ijk\rangle\langle ijk|$, where $p_{ij}=\sum_kp_{ijk}$, $p_{jk}=\sum_ip_{ijk}$, $p_j=\sum_{i,k}p_{ijk}$ and the ratio is $0$ when $p_j=0$;
--   2. if $p_{ijk}\ne p_{ij}p_{jk}/p_j$ for some $(i,j,k)$, then $[M,M^\dagger]=0$, $\rho_{ABC}\ne MM^\dagger$ and $I(A:C|B)_\rho>0$;
--   3. such a distribution exists: there is a joint distribution on $\{0,1\}\times\{0\}\times\{0,1\}$ with $p_{ijk}\ne p_{ij}p_{jk}/p_j$ for some $(i,j,k)$, whose classical state has $[M,M^\dagger]=0$, $\rho_{ABC}\ne MM^\dagger$ and $I(A:C|B)_\rho>0$.
--
--   Hence the converse of Corollary 2.3 fails.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type in Type; register order A, B, C fixed once for the mission
--   - reading: ρ_B^{-1/2} (not defined by the paper when ρ_B is singular) → generalized inverse square root cfc (x ↦ x^(-1/2)): λ^{-1/2} on positive eigenvalues, 0 on the kernel; reason: notation; Theorem 1.1, which the proof invokes, works under supp ρ ⊆ supp σ only, and the statements hold for singular ρ_B with this reading; no invertibility is assumed
--   - encoding: S(ρ) = −Tr(ρ log ρ), base of log not fixed → QAlgorithms.vnEntropy, log base 2 (0 log 0 = 0); reason: a vanishing statement does not depend on the base; base 2 is used mission-wide because of the Section 3 constants
--   - reading: p_ij p_jk / p_j (undefined when p_j = 0) → 0 when p_j = 0 (Lean's x / 0 = 0); reason: p_j = 0 forces p_ij = p_jk = 0, and MM† has entry 0 there because ρ_B^{-1/2} vanishes on the kernel; the paper's formula holds with this value
--   - reading: 'in general, p_ijk ≠ p_ij p_jk / p_j. Therefore we have a specific example in which [M, M†] = 0, and ρ_ABC ≠ MM†, i.e. I(A:C|B)ρ > 0' → clause 2 for every distribution with some p_ijk ≠ p_ij p_jk / p_j, and clause 3: such a distribution exists on 2 × 1 × 2 indices; reason: the paper's argument read as a universal implication together with the existence of an instance; clause 3 is the paper's 'specific example'
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 3 (classical example: [M, M†] = 0 does not imply vanishing CMI), p. 5

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_69.hex_0f.Def_ZhangCMISelfComm_CMI
import Definitions.hex_fd.hex_8b.Def_ZhangCMISelfComm_OperatorM
import Definitions.hex_5d.hex_12.Def_ZhangCMISelfComm_selfCommutator
import Definitions.hex_2b.hex_e2.Def_ZhangCMISelfComm_ClassicalState

open scoped Matrix

namespace ZhangCMISelfComm

/-- L. Zhang, arXiv:1212.5023v2, Section 3 (pp. 5-6), the classical example showing that
`[M, M†] = 0` does not imply `I(A:C|B)_ρ = 0`. For every joint distribution `p` on finite
`A × (B × C)` and `ρ = Σ p_ijk |ijk⟩⟨ijk|`:
(a) `MM† = M†M = Σ (p_ij p_jk / p_j) |ijk⟩⟨ijk|` (ratio `0` when `p_j = 0`);
(b) if `p_ijk ≠ p_ij p_jk / p_j` for some `(i, j, k)`, then `[M, M†] = 0`, `ρ ≠ MM†` and
`I(A:C|B)_ρ > 0`;
(c) such a distribution exists (on `2 × 1 × 2` indices), giving a state with `[M, M†] = 0`,
`ρ ≠ MM†` and `I(A:C|B)_ρ > 0`. -/
theorem classical_example :
    (∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] (p : A × (B × C) → ℝ),
      IsJointDistribution p →
        (opM (classicalState p) * (opM (classicalState p))ᴴ =
            Matrix.diagonal (fun x => (markovRatio p x : ℂ)) ∧
          (opM (classicalState p))ᴴ * opM (classicalState p) =
            Matrix.diagonal (fun x => (markovRatio p x : ℂ))) ∧
        ((∃ x, p x ≠ markovRatio p x) →
          selfCommutator (opM (classicalState p)) = 0 ∧
            classicalState p ≠ opM (classicalState p) * (opM (classicalState p))ᴴ ∧
            0 < cmi (classicalState p))) ∧
    (∃ p : Fin 2 × (Fin 1 × Fin 2) → ℝ, IsJointDistribution p ∧ (∃ x, p x ≠ markovRatio p x) ∧
      selfCommutator (opM (classicalState p)) = 0 ∧
      classicalState p ≠ opM (classicalState p) * (opM (classicalState p))ᴴ ∧
      0 < cmi (classicalState p)) := by sorry

end ZhangCMISelfComm
