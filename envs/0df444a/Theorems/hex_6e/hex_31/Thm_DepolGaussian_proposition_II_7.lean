-- Prove2me | Theorems.hex_6e.hex_31.Thm_DepolGaussian_proposition_II_7
-- name    : DepolGaussian.proposition_II_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:33.353617+00:00
-- url     : https://prove2.me/theorems/6e3178cf-12c1-5749-b05e-3326d7e351b6
-- title:
--   Proposition II.7: $|u\rangle\langle v|^{\otimes M}$ span $L(\mathrm{Sym}^M)$ and $\Phi^\eta_{M\to N}(|u\rangle\langle v|^{\otimes M})=\frac{g^{M-N}}{q_N}S_N(A_{u,v})$
-- statement:
--   (i) The operators $|u\rangle\langle v|^{\otimes M}$, $u,v\in\mathbb C^2$ unit vectors, span $L(Q_{M,M})=L(\mathrm{Sym}^M(\mathbb C^2))$.
--
--   (ii) Let $0\le\eta\le1$, $g=\langle v|u\rangle$ and $A_{u,v}=\mathcal D_\eta(|u\rangle\langle v|)$. For every sector $N$ of $M$ whose block has positive probability $p_N>0$,
--   $$\Phi^\eta_{M\to N}\big(|u\rangle\langle v|^{\otimes M}\big)=\frac{g^{M-N}}{q_N}S_N(A_{u,v}).\qquad(\text{II.9})$$
--
--   Differences from the source:
--   - encoding: operators on Sym^n(C²) ⊂ (C²)^{⊗n} → matrices in the Dicke basis |D^n_0⟩,…,|D^n_n⟩ (Fin (n+1)), lifted to (C²)^{⊗n} by V X V† (symLift); reason: V : |k⟩ ↦ |D^n_k⟩ is an isometry onto Sym^n(C²); same operators
--   - encoding: Φ^η_{M→N} defined through the Schur–Weyl block of (7) via an unspecified identification Q_{M,N} ≅ Sym^N(C²) → condChannel: Φ^η_{M→N}(X) = (m_{M,N}/p_N) J_N† D_η^{⊗M}(X) J_N with the equivariant copy J_N φ = φ ⊗ |Ψ⁻⟩^{⊗(M−N)/2} of Q_{M,N}; reason: J_N is GL(2)-equivariant (g^{⊗M}J_N = det(g)^{(M−N)/2} J_N S_N(g)), so by Schur's lemma this is the normalized block of (7) for every equivariant identification; Theorem 1 asserts the block decomposition with it
--   - encoding: 'every block with positive probability' → 0 < pN η M N with p_N = m_{M,N}(ab)^{(M−N)/2} q_N; reason: by Lemma II.2 this is the block probability; Φ^η_{M→N} is defined only on such blocks
--   - reading: η not restated (the printed proof covers 0 ≤ η < 1) → 0 ≤ η ≤ 1; reason: standing range; at η = 1 only N = M has p_N > 0 and (II.9) holds there with q_M = 1, Φ = id
-- source:
--   arXiv:2609.39747v3, Proposition II.7, p. 13

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

open scoped ComplexConjugate

namespace DepolGaussian

/-- Proposition II.7 (arXiv:2609.39747v3, p. 13). Let `|u⟩, |v⟩ ∈ ℂ²` be unit vectors,
`g = ⟨v|u⟩` and `A_{u,v} = D_η(|u⟩⟨v|)`. (i) The operators `|u⟩⟨v|^{⊗M}` (restricted to
`Sym^M(ℂ²) = Q_{M,M}`, Dicke basis) span `L(Sym^M(ℂ²))`. (ii) For every `η ∈ [0,1]` and every
sector `N` of `M` with positive probability `p_N > 0`,
`Φ^η_{M→N}(|u⟩⟨v|^{⊗M}) = (g^{M−N}/q_N) S_N(A_{u,v})`. -/
theorem proposition_II_7 (M : ℕ) :
    Submodule.span ℂ {Y : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ |
        ∃ u v : Fin 2 → ℂ, IsUnitVec u ∧ IsUnitVec v ∧
          Y = symRestrict M (tpow (Matrix.vecMulVec u (star v)) M)} = ⊤ ∧
    ∀ (η : ℝ), 0 ≤ η → η ≤ 1 → ∀ (N : ℕ), N ≤ M → N % 2 = M % 2 → 0 < pN η M N →
      ∀ (u v : Fin 2 → ℂ), IsUnitVec u → IsUnitVec v →
        condChannel η M N (symRestrict M (tpow (Matrix.vecMulVec u (star v)) M)) =
          (((∑ i, conj (v i) * u i) ^ (M - N) / (qN η N : ℂ)) •
            Sn N (depol η (Matrix.vecMulVec u (star v)))) := by sorry

end DepolGaussian
