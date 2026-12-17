-- Prove2me | Theorems.hex_d7.hex_65.Thm_OneBitRenyi_lemma_3_2
-- name    : OneBitRenyi.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:41.784659+00:00
-- url     : https://prove2.me/theorems/d7654a0d-d718-545c-bfff-fa8d82e19198
-- title:
--   Lemma 3.2 — complementary reductions of a pure state have the same nonzero spectrum (one and two copies)
-- statement:
--   Let $V:\mathcal H\to\mathcal K\otimes\mathcal L$ be an isometry, $E(X)=\mathrm{Tr}_{\mathcal L}(VXV^*)$ and $\Phi(X)=\mathrm{Tr}_{\mathcal K}(VXV^*)$. For every unit vector $x$, $E(|x\rangle\langle x|)$ and $\Phi(|x\rangle\langle x|)$ have the same nonzero eigenvalues, including multiplicities. The same holds for $V^{\otimes2}$: for every unit $y\in\mathcal H\otimes\mathcal H$, $(E\otimes E)(|y\rangle\langle y|)$ and $(\Phi\otimes\Phi)(|y\rangle\langle y|)$ have the same nonzero eigenvalues with multiplicities.
--
--   Differences from the source:
--   - encoding: isometry $V$; same nonzero eigenvalues with multiplicities → a matrix `V` with `Vᴴ * V = 1`; equality of the multisets of nonzero roots of the characteristic polynomials; reason: Lean convention; same instances
--   - encoding: $V^{\otimes2}$ and its reductions → `tensorMap E E`, `tensorMap Φ Φ` applied to $|y\rangle\langle y|$; reason: these are the reductions of $(V\otimes V)y$ after the reordering $\mathcal K\otimes\mathcal L\otimes\mathcal K\otimes\mathcal L\cong(\mathcal K\otimes\mathcal K)\otimes(\mathcal L\otimes\mathcal L)$ used by the paper
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Lemma 3.2, p. 7

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel

open Matrix
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Lemma 3.2** (complementary reductions of a pure state), arXiv:2609.18747v1, p. 7. Let
`V : H → K ⊗ L` be an isometry (`V* V = I`), `E(X) = Tr_L(V X V*)` and `Φ(X) = Tr_K(V X V*)`. For
every unit vector `x ∈ H`, `E(|x⟩⟨x|)` and `Φ(|x⟩⟨x|)` have the same nonzero eigenvalues, including
multiplicities; the same holds for `(E ⊗ E)(|y⟩⟨y|)` and `(Φ ⊗ Φ)(|y⟩⟨y|)` for every unit
`y ∈ H ⊗ H` (the two-copy channels of `V^{⊗2}`). Eigenvalues with multiplicity are the roots of the
characteristic polynomial. -/
theorem lemma_3_2 {h k l : Type*} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] (V : Matrix (k × l) h ℂ) (hV : Vᴴ * V = 1) :
    let E : Matrix h h ℂ → Matrix k k ℂ := fun X => ptraceSnd (V * X * Vᴴ)
    let Φ : Matrix h h ℂ → Matrix l l ℂ := fun X => ptraceFst (V * X * Vᴴ)
    (∀ x : h → ℂ, star x ⬝ᵥ x = 1 →
      (E (pureState x)).charpoly.roots.filter (· ≠ 0) =
        (Φ (pureState x)).charpoly.roots.filter (· ≠ 0)) ∧
    (∀ y : h × h → ℂ, star y ⬝ᵥ y = 1 →
      (tensorMap E E (pureState y)).charpoly.roots.filter (· ≠ 0) =
        (tensorMap Φ Φ (pureState y)).charpoly.roots.filter (· ≠ 0)) := by sorry

end OneBitRenyi
