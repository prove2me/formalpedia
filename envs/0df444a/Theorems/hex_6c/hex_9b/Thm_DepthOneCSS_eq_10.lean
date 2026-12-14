-- Prove2me | Theorems.hex_6c.hex_9b.Thm_DepthOneCSS_eq_10
-- name    : DepthOneCSS.eq_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:04.603026+00:00
-- url     : https://prove2.me/theorems/6c9b7341-4f0b-5086-80d9-09af497eeffa
-- title:
--   Eq. (10) — $WZ_iW^\dagger=Z(F_i)$ for every twist and kernel
-- statement:
--   For any $M\in\mathbb F_2^{\sigma\times\kappa}$ and any twist $N\in\mathbb F_2^{\kappa\times\sigma}$ (and any kernel), the coupling $W=U_MV_N$ carries each seed operator $Z_i$ to the Z parity of its set: $WZ_iW^\dagger=Z(F_i)$, $F_i=\{i\}\cup\{q:M_{iq}=1\}$.
--
--   Differences from the source:
--   - encoding: W = U_M V_N, products of CNOTs → basis permutations (s,u) ↦ (s + Mu, u) and (s,u) ↦ (s, u + Ns), W = U_M V_N with V_N applied first; reason: each circuit is a product of commuting CNOTs, whose product acts exactly so on basis states
--   - encoding: the seed operator Z_i → pauliZ of the indicator of the seed qubit i (inlVec (Pi.single i 1)); reason: Z(v) = ∏_{q∈v} Z_q
-- source:
--   arXiv:2610.06730v1, Eq. (10) (Section IV A, PDF 6), p. 6

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (10) (Sec. IV A, p. 6): for every twist `V_N` and every kernel, the coupling
`W = U_M V_N` carries each seed `Z_i` to the Z parity of its set,
`W Z_i W† = Z(F_i)`. -/
theorem eq_10 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (i : σ) :
    opW M N * pauliZ (inlVec (Pi.single i 1) : BVec (σ ⊕ κ)) * (opW M N)ᴴ =
      pauliZ (ind (setF M i)) := by sorry

end DepthOneCSS
