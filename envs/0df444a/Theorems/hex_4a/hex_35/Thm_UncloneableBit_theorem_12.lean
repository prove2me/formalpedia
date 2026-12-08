-- Prove2me | Theorems.hex_4a.hex_35.Thm_UncloneableBit_theorem_12
-- name    : UncloneableBit.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:01.853678+00:00
-- url     : https://prove2.me/theorems/4a3552c2-a779-5c26-a0d9-90db70a92566
-- title:
--   Theorem 12: an invariant attack with $\pi_B=\pi_C=U^{\otimes m}\otimes\overline U^{\otimes m}$, $m=O(d^{1/4})$, loses only $O(d^{-1/8})$
-- statement:
--   There are constants $C_1,C_2>0$ such that for every even $d=2k\ge2$ there are $m\in\mathbb N$ with $m\le C_2d^{1/4}$ and a cloning attack $A$ for $Q_{\mathcal U(d),2}$ in which Bob and Charlie both hold $(\mathbb C^d)^{\otimes m}\otimes(\mathbb C^d)^{\otimes m}$, $A$ is unitarily invariant with $\pi_B(U)=\pi_C(U)=U^{\otimes m}\otimes\overline U^{\otimes m}$, and $\mathfrak c(Q_{\mathcal U(d),2},A)\ge\mathfrak c(Q_{\mathcal U(d),2})-C_1d^{-1/8}$.
--
--   Differences from the source:
--   - encoding: d ∈ ℕ even, H_A = ℂ² ⊗ ℂ^{d/2} (register {0,1} × [d/2]) → d = 2k with k ≥ 1, H_A indexed by Fin 2 × Fin k; reason: Definition 1's register; d = 0 is excluded because σ_x = (2/d)|x⟩⟨x| ⊗ I is undefined there
--   - reading: O(·) with f = O(g) iff lim f/g < ∞ (p. 22) → an explicit constant uniform in d, for all even d ≥ 2; reason: the limit is read as a limsup (f ≤ C g eventually); for d-indexed bounded quantities 'eventually' and 'for all d ≥ 2' agree after enlarging the constant
--   - reading: the representations π_B(U) = π_C(U) = U^{⊗m} ⊗ Ū^{⊗m} → Bob's and Charlie's registers are (Fin m → A) × (Fin m → A) and the attack is invariant under tensorRep m m for both; reason: the representation's space is the register; U^{⊗m} ⊗ Ū^{⊗m} is a continuous unitary representation, so this is a unitarily-invariant attack
--   - encoding: c(Q) = sup_A c(Q, A) → sSup of the success probabilities of all attacks on Fin b, Fin c, b, c ∈ ℕ; reason: the set is nonempty and contained in [0, 1] (the trace terms are probabilities), so sSup is the true supremum
--   - encoding: POVMs {B^k_x}, {C^k_x} for each key k, and c(Q) the supremum over all cloning attacks → POVM families with entrywise measurable key dependence (fields of CloningAttack), and c(Q) the supremum over such attacks; reason: Eq. (2) integrates k ↦ Tr[(B^k_x ⊗ C^k_x)Φ(σ^k_x)], which needs measurability, and the proof of Lemma 2 (p. 6) takes the near-optimal attack with measurable key dependence
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Theorem 12, p. 11

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory

namespace UncloneableBit

/-- Theorem 12, arXiv:2603.08916v2, p. 11: there is a unitarily-invariant cloning attack `A` for
`Q_{U(d),2}` with `c(Q_{U(d),2}, A) ≥ c(Q_{U(d),2}) − O(1/d^{1/8})` whose representations are
`π_B(U) = π_C(U) = U^{⊗m} ⊗ Ū^{⊗m}` with `m = O(d^{1/4})`. Both `O(·)` are constants `C₁`, `C₂`
independent of `d = 2k`; Bob's and Charlie's registers are `(ℂ^d)^{⊗m} ⊗ (ℂ^d)^{⊗m}`. -/
theorem theorem_12 :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ,
      (m : ℝ) ≤ C₂ * ((2 * k : ℕ) : ℝ) ^ (1 / 4 : ℝ) ∧
      ∃ att : CloningAttack (haarQECM k)
          ((Fin m → Fin 2 × Fin k) × (Fin m → Fin 2 × Fin k))
          ((Fin m → Fin 2 × Fin k) × (Fin m → Fin 2 × Fin k)),
        att.IsInvariantWith (tensorRep (Fin 2 × Fin k) m m) (tensorRep (Fin 2 × Fin k) m m) ∧
        cloningValue (haarQECM k) - C₁ * ((2 * k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤ successProb att := by sorry

end UncloneableBit
