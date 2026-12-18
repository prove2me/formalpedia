-- Prove2me | Theorems.hex_c9.hex_88.Thm_SFHeisGap_fact_3
-- name    : SFHeisGap.fact_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:15.677408+00:00
-- url     : https://prove2.me/theorems/c9882c32-8421-5de9-bb31-ac0f7ce87510
-- title:
--   Fact 3 (Gibbs states) — $e^{-\beta H}/\operatorname{Tr}e^{-\beta H}\in LY(1)$ for every $H\in\mathsf{SF}(n)$ and $\beta\ge0$
-- statement:
--   For every Suzuki-Fisher Hamiltonian $H\in\mathsf{SF}(n)$ (Definition 1, cross couplings $J^{xy},J^{yx}$ and arbitrary transverse fields allowed) and every real $\beta\ge0$, the Gibbs state $e^{-\beta H}/\operatorname{Tr}(e^{-\beta H})$ is in $LY(1)$: the generating polynomial $\sum_{x,y}\langle x|e^{-\beta H}/\operatorname{Tr}e^{-\beta H}|y\rangle z^xw^y$ of its flattening has no zero with all $|z_i|,|w_i|<1$.
--
--   Differences from the source:
--   - reading: the norm in Eq. (3) is not named → the operator (spectral) norm of the real 2×2 coupling matrix (the ℓ² operator norm, largest singular value); reason: the paper says (3) becomes J^z ≥ max{|J^xx|,|J^yy|} when J^xy = J^yx = 0, which excludes the Frobenius norm; the Comment on p. 4 reduces each edge to J^xy = J^yx = 0 by Z-rotations, under which the reduced diagonal entries are ± the singular values, so (3) must bound the largest singular value
--   - encoding: a graph G = (V, E) with n vertices, the sum over (i,j) ∈ E → a SimpleGraph on Fin n, each edge listed once as (i,j) with i < j and couplings J•(i,j); reason: with both J^xy and J^yx free the orientation loses no generality; same Hamiltonians
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Fact 3 (Gibbs states), p. 4

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Fact 3 (Gibbs states)** (arXiv:2607.14401v1, Fact 3, p. 4). For every Suzuki-Fisher
Hamiltonian `H ∈ SF(n)` (Definition 1, with the cross couplings `J^{xy}`, `J^{yx}` and arbitrary
transverse fields) and every `β ≥ 0`, the Gibbs state `e^{−βH}/Tr(e^{−βH})` is in `LY(1)`: the
flattening `x, y ↦ ⟨x|e^{−βH}/Tr e^{−βH}|y⟩` has no zero in the open unit polydisk in `2n`
variables. -/
theorem fact_3 {n : ℕ} (D : HeisData n) (hD : D.IsSF) (β : ℝ) (hβ : 0 ≤ β) :
    IsLY 1 (flatten (gibbs β D.ham)) := by sorry

end SFHeisGap
