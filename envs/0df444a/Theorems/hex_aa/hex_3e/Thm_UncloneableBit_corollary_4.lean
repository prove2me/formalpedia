-- Prove2me | Theorems.hex_aa.hex_3e.Thm_UncloneableBit_corollary_4
-- name    : UncloneableBit.corollary_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:48.432184+00:00
-- url     : https://prove2.me/theorems/aa3ec21c-3bb9-5e6b-81d3-19ace289fe53
-- title:
--   Corollary 4: the $\varepsilon$-optimal symmetric unitarily-invariant attack can be chosen finite-dimensional and pure
-- statement:
--   For every even $d=2k\ge2$ and every $\varepsilon>0$ there is a finite-dimensional symmetric unitarily-invariant cloning attack $A$ for $Q_{\mathcal U(d),2}$ (on $\mathbb C^b\otimes\mathbb C^b$) that is pure — $B^I_0$ is a projector (so $B^I_1=I-B^I_0$) and $\Phi(\rho)=V\rho V^\dagger$ for an isometry $V:\mathbb C^d\to\mathbb C^b\otimes\mathbb C^b$ — with $\mathfrak c(Q_{\mathcal U(d),2},A)\ge\mathfrak c(Q_{\mathcal U(d),2})-\varepsilon$.
--
--   Differences from the source:
--   - encoding: d ∈ ℕ even, H_A = ℂ² ⊗ ℂ^{d/2} (register {0,1} × [d/2]) → d = 2k with k ≥ 1, H_A indexed by Fin 2 × Fin k; reason: Definition 1's register; d = 0 is excluded because σ_x = (2/d)|x⟩⟨x| ⊗ I is undefined there
--   - reading: symmetric unitarily-invariant attack, parametrised (H_B, {B^I_x}, π_B, Φ) (Definition 2, p. 6) → Bob and Charlie on the same Fin b, same representation π and same reference measurement B^I_x = C^I_x; nothing on Φ; reason: the parametrisation names one space, one measurement and one representation for both parties
--   - reading: 'the unitarily-invariant strategy of the theorem can be chosen … pure (B^I_0 is a projector and Φ is an isometry)' → Corollary 4 restates Theorem 3's conclusion with the extra clauses IsProjector (B^I_0) and Φ(ρ) = VρV†, V†V = I; reason: the corollary refers to the attack of Theorem 3 (symmetric, ε-optimal); 'Φ is an isometry' means Φ is conjugation by an isometry
--   - encoding: c(Q) = sup_A c(Q, A) → sSup of the success probabilities of all attacks on Fin b, Fin c, b, c ∈ ℕ; reason: the set is nonempty and contained in [0, 1] (the trace terms are probabilities), so sSup is the true supremum
--   - encoding: POVMs {B^k_x}, {C^k_x} for each key k, and c(Q) the supremum over all cloning attacks → POVM families with entrywise measurable key dependence (fields of CloningAttack), and c(Q) the supremum over such attacks; reason: Eq. (2) integrates k ↦ Tr[(B^k_x ⊗ C^k_x)Φ(σ^k_x)], which needs measurability, and the proof of Lemma 2 (p. 6) takes the near-optimal attack with measurable key dependence
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Corollary 4, p. 8

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory

namespace UncloneableBit

/-- Corollary 4, arXiv:2603.08916v2, p. 8: the symmetric unitarily-invariant attack of Theorem 3
can be chosen finite-dimensional and pure: for all `ε > 0` there is one on `ℂ^b`, `b ∈ ℕ`, with
`B^I_0` a projector and `Φ(ρ) = VρV†` for an isometry `V : ℂ^d → ℂ^b ⊗ ℂ^b`, and
`c(Q_{U(d),2}, A) ≥ c(Q_{U(d),2}) − ε`. -/
theorem corollary_4 (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin b)),
      att.IsSymmetricUnitarilyInvariant ∧ att.IsPure 0 ∧
        cloningValue (haarQECM k) - ε ≤ successProb att := by sorry

end UncloneableBit
