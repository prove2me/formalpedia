-- Prove2me | Theorems.hex_a3.hex_7c.Thm_EisertEntQIT_ClassicalInfo_lemma_5_5
-- name    : EisertEntQIT.ClassicalInfo.lemma_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:48.477635+00:00
-- url     : https://prove2.me/theorems/a37c1c44-b938-5482-b6b6-55c0857be8ae
-- title:
--   Lemma 5.5 (corrected: (5.54) normalized by (n!)⁻² with adjoints) — the permuted state is $\sum_j\sum_{\alpha_j,\beta_j}p_j|\psi_j(\alpha_j,\beta_j)\rangle\langle\psi_j(\alpha_j,\beta_j)|$
-- statement:
--   Let $\mathcal H=\mathcal H_A\otimes\mathcal H_B$ with $\mathcal H_A=\mathcal H_B=(\mathbb C^2)^{\otimes2J}$, $n=2J$, and let $|j,m,\alpha_j\rangle$ ($j=0,\dots,J$, $m=-j,\dots,j$, $\alpha_j=1,\dots,d_j$, $d_j=\frac{2j+1}{2J+1}\binom{2J+1}{J-j}$) be an angular-momentum basis of $(\mathbb C^2)^{\otimes2J}$: orthonormal, with $J_z|j,m,\alpha_j\rangle=m|j,m,\alpha_j\rangle$, $J_+|j,j,\alpha_j\rangle=0$ and $J_-|j,m,\alpha_j\rangle=\sqrt{(j+m)(j-m+1)}|j,m-1,\alpha_j\rangle$ for the collective spin. Let
--   $$|\phi\rangle=\sum_{j=0}^J\sum_{m=-j}^j\sum_{\alpha_j=1}^{d_j}\frac{|j,m,\alpha_j\rangle|j,m,\alpha_j\rangle}{\sqrt{2^n}}\quad(5.53).$$
--   Then the state
--   $$\sigma=\frac1{(n!)^2}\sum_{\pi_A,\pi_B\in S_n}(\pi_A\otimes\pi_B)|\phi\rangle\langle\phi|(\pi_A\otimes\pi_B)^\dagger\quad(5.54)$$
--   can be written as
--   $$\sigma=\sum_{j=0}^J\sum_{\alpha_j,\beta_j=1}^{d_j}p_j|\psi_j(\alpha_j,\beta_j)\rangle\langle\psi_j(\alpha_j,\beta_j)|\quad(5.55),$$
--   where $|\psi_j(\alpha_j,\beta_j)\rangle=\sum_{m=-j}^j|j,m,\alpha_j\rangle|j,m,\beta_j\rangle/\sqrt{2j+1}$ (5.56) and $p_j=(2j+1)/(2^{2J}d_j)$ (5.57).
--
--   Differences from the source:
--   - correction: σ = ∑_{π_A,π_B∈S_n}(π_A⊗π_B)ρ(π_A⊗π_B) (printed without normalization and without the adjoint) → σ = (n!)^{-2} ∑_{π_A,π_B}(π_A⊗π_B)ρ(π_A⊗π_B)† (forgetOrder); reason: as printed σ has trace (n!)² and is not a state; the proof treats σ as a state (its weights d_j²p_j sum to ∑_j(2j+1)d_j/2^{2J} = 1) and the loss of order is a uniform mixture over the permutations; the adjoint is needed for a conjugation by a non-symmetric permutation unitary (inventory planning note on prop-5.4)
--   - generalization: the basis |j,m,α_j⟩ constructed in (5.48)–(5.49) from Dicke states |j,m⟩ times singlets, combined by permutation operators → any orthonormal family e satisfying the collective-spin relations J_z, J_+ (top), J_- (IsSchurWeylBasis); reason: the books basis is orthonormal (5.50) and satisfies these relations (Dicke states carry the standard ladder coefficients, singlets are annihilated by J_±, permutations commute with the collective spin); the proof uses only that S_n acts on the label α_j and SU(2) on m (5.46)–(5.47), which the relations imply
--   - generalization: n = 2J with J = 1, 2, … (context of Proposition 5.4) → every J ∈ ℕ; reason: J = 0 (one-dimensional spaces, d_0 = p_0 = 1) is a true trivial instance; the books range is included
--   - encoding: labels m = −j, …, j and α_j = 1, …, d_j → k = m + j ∈ Fin (2j+1) and α ∈ Fin d_j (0-based); reason: relabelling; same family
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 5.5, p. 94

import Mathlib
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic
import Definitions.hex_c9.hex_f5.Def_EisertEntQIT_ClassicalInfo_Permuted

namespace EisertEntQIT.ClassicalInfo

/-- **Lemma 5.5** (Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1,
Lemma 5.5, pp. 94–95, PDF 104–105).

Let `H = H_A ⊗ H_B`, `H_A = H_B = (ℂ²)^{⊗2J}`, `n = 2J`, let `|j, m, α_j⟩` be an angular-momentum
(Schur–Weyl) basis of `(ℂ²)^{⊗2J}` and `|φ⟩ = ∑_{j,m,α_j} |j,m,α_j⟩|j,m,α_j⟩/√(2^n)` (5.53). Then the
state obtained by forgetting the order of the particles on both sides,
`σ = (n!)^{-2} ∑_{π_A, π_B ∈ S_n} (π_A ⊗ π_B)|φ⟩⟨φ|(π_A ⊗ π_B)†` (5.54), is
`σ = ∑_{j=0}^J ∑_{α_j, β_j = 1}^{d_j} p_j |ψ_j(α_j, β_j)⟩⟨ψ_j(α_j, β_j)|` (5.55), with
`|ψ_j(α_j, β_j)⟩ = ∑_{m=−j}^j |j,m,α_j⟩|j,m,β_j⟩/√(2j+1)` (5.56) and `p_j = (2j+1)/(2^{2J} d_j)`
(5.57). -/
theorem lemma_5_5 (J : ℕ) (e : SWIndex J → Qubits (2 * J) → ℂ) (he : IsSchurWeylBasis J e) :
    forgetOrder (EisertEntQIT.ModifiedREE.pureState (phiSW e)) =
      ∑ j : Fin (J + 1), ∑ α : Fin (spinMultiplicity J j), ∑ β : Fin (spinMultiplicity J j),
        ((weightMaxEnt J j : ℝ) : ℂ) • EisertEntQIT.ModifiedREE.pureState (psiSW e j α β) := by sorry

end EisertEntQIT.ClassicalInfo
