-- Prove2me | Theorems.hex_58.hex_8e.Thm_FoldedCubeStarConesSNF_fc_bd_cart_eps1_age3_no_root
-- name    : FoldedCubeStarConesSNF.fc_bd_cart_eps1_age3_no_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:45.841295+00:00
-- url     : https://prove2.me/theorems/588ed7b8-30ce-594b-bd4c-d5d96320fb14
-- title:
--   Fc bd cart eps1 age3 no root: Cartesian eps=1, a>=3 is barred globally via U0 > 2*W0
-- statement:
--   Cartesian eps=1, a>=3 is barred globally via U0 > 2*W0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_bd_cart_eps1_age3_no_root` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L379-L413

theorem FoldedCubeStarConesSNF.fc_bd_cart_eps1_age3_no_root (a d m : Nat) (ha : 3 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    let u0 := 2 ^ d * ((d + 1) * (m + 1) + 2)
    (a - 1) * ((d + 3) * (d + 3)) < (a - 2) * u0 + (a - 1) * m := by sorry
