-- Prove2me | Theorems.hex_79.hex_49.Thm_BipartiteQS_Flower_corollary_4_23
-- name    : BipartiteQS.Flower.corollary_4_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:09.473483+00:00
-- url     : https://prove2.me/theorems/79498035-99ff-5da3-8b1d-adc06207a991
-- title:
--   Corollary 4.23 — locking of accessible information: I_acc(½E₀ + ½E₁) = ½ log d
-- statement:
--   Let $U$ be a Fourier transform of the finite abelian group $G$ labelling the basis of $\mathbb C^G$, $d=|G|$, and let $E=\tfrac12E_0+\tfrac12E_1=\{\tfrac1{2d},U_j|i\rangle\}_{i\in G,\,j\in\{0,1\}}$ with $U_0=\mathbb 1$, $U_1=U$. Then $I_{acc}(E)=\tfrac12\log d$: every measurement gives $I(X;Y)\le\tfrac12\log d$ for the uniformly distributed label $X$ and outcome $Y$, and some measurement attains it.
--
--   Differences from the source:
--   - generalization: U the Fourier transform of Z_d, or more generally of a finite Abelian group labelling the ensemble E_0 (e.g. H^⊗ℓ for Z_2^ℓ) → IsFourierTransform U: U h g = χ_g(h)/√|G| for some bijection g ↦ χ_g of a finite abelian group G (|G| = d) onto its characters, not required to be a group isomorphism; reason: specializes to the discrete Fourier transform of Z_d (χ_g(h) = e^{2πigh/d}) and to H^⊗ℓ (χ_g(h) = (−1)^{g·h}); any such U is the Fourier transform with its columns relabelled, which leaves the set of states of E_1 unchanged, so the quantities in the statement (functions of that set, or of the flower state up to the local controlled relabelling on AA′ and BB′) are the same
--   - encoding: I_acc(E) = max over measurements M of I(X;Y) (p. xx), X uniform over the labels ij → IsAccessibleInfo (IsGreatest of the set of I(X;Y) over POVMs with outcome set Fin n, n ∈ ℕ), joint law P(x,y) = p_x Re Tr(M_y ρ_x), Shannon entropies in bits; reason: every finite outcome set is in bijection with some Fin n; the thesis's max is a greatest element, attained by measuring in one of the two bases (proof, p. 146)
--   - encoding: ensemble E = ½E_0 + ½E_1 on a d-dimensional H → weights 1/(2|G|) and states U_j|i⟩⟨i|U_j† labelled by G × Fin 2; reason: literal; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 4.23, p. 146

import Mathlib
import Definitions.hex_0f.hex_e4.Def_BipartiteQS_Flower_IsFourierTransform
import Definitions.hex_05.hex_46.Def_BipartiteQS_Flower_AccessibleInfo

noncomputable section

namespace BipartiteQS.Flower

/-- Corollary 4.23, Christandl 2006, arXiv:quant-ph/0604183v1, p. 146: for the Fourier
transform `U` of a finite abelian group `G` (`d = |G|`) and the ensemble
`E = ½E_0 + ½E_1 = {1/(2d), U_j|i⟩}_{i ∈ G, j ∈ {0,1}}`, `I_acc(E) = ½ log d`
(a maximum over measurements, attained). -/
theorem corollary_4_23 {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U : Matrix G G ℂ) (hU : IsFourierTransform U) :
    IsAccessibleInfo (mixedEnsembleWeight G) (mixedEnsembleState U)
      ((1 / 2 : ℝ) * Real.logb 2 (Fintype.card G)) := by sorry

end BipartiteQS.Flower
