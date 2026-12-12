-- Prove2me | Theorems.hex_5a.hex_b5.Thm_FoldedCubeStarConesSNF_fc_bd_cart_eps0_no_root
-- name    : FoldedCubeStarConesSNF.fc_bd_cart_eps0_no_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:14:39.908378+00:00
-- url     : https://prove2.me/theorems/5ab57ea2-5e9d-574f-84de-e898a08dae74
-- title:
--   Fc bd cart eps0 no root: Cartesian det BStar(D, 0): zero eps=0 collapses globally via U0 > W0
-- statement:
--   Cartesian det BStar(D, 0): zero eps=0 collapses globally via U0 > W0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FoldedCubeStarConesSNF.fc_bd_cart_eps0_no_root` from `src/lean/FoldedCubeStarConesSNFCore.lean` (`ARR-2026-32XZVAKQZ49XCS73`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pascal-Fused Triple-Product Cones of Folded Hypercubes and Stars: Lucas-Catalan Twin-Pair Square Trees, Tri-Channel Clebsch Pell Hyperbolas, and Shifted Quotien", AIRR.SCIENCE record ARR-2026-32XZVAKQZ49XCS73, https://airr.science/papers/ARR-2026-32XZVAKQZ49XCS73/ — src/lean/FoldedCubeStarConesSNFCore.lean#L350-L372

theorem FoldedCubeStarConesSNF.fc_bd_cart_eps0_no_root (a d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    let u0 := 2 ^ d * ((d + 1) * (m + 1) + 2)
    2 * (a - 1) * ((d + 3) * (d + 3)) < (3 * a - 4) * u0 + 2 * (a - 1) * m ∨ a = 1 := by sorry
