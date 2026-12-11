-- Prove2me | Theorems.hex_95.hex_6a.Thm_HypercubeStarConesSNF_hyp_star_strong_sporadic_witnesses
-- name    : HypercubeStarConesSNF.hyp_star_strong_sporadic_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:16:11.872362+00:00
-- url     : https://prove2.me/theorems/956a1330-2d65-53ee-ae0e-9a0a7376b791
-- title:
--   Hyp star strong sporadic witnesses: Theorem 2.1(3a): Exact 4 sporadic Strong distance collapses verify det B_Star(D, 2) = 0
-- statement:
--   Theorem 2.1(3a): Exact 4 sporadic Strong distance collapses verify det B_Star(D, 2) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_strong_sporadic_witnesses` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L365-L382

theorem HypercubeStarConesSNF.hyp_star_strong_sporadic_witnesses :
    let bd2 := fun (a eps d m : Int) =>
      let c_th := d
      let b_th := d + 1
      let p2 : Int := 2 ^ d.toNat
      let m00 := (2 - eps) * (a - 1)
      let m01 := p2
      let m02 := p2 * m
      let m10 := a
      let m11 := 2 * p2 - c_th - 2
      let m12 := 2 * p2 * m - b_th * m
      let m20 := a
      let m21 := 2 * p2 - b_th
      let m22 := 2 * p2 * m - c_th - 2
      m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) + m02 * (m10 * m21 - m11 * m20)
    bd2 1 0 2 2 = 0 ∧ bd2 5 0 2 3 = 0 ∧ bd2 3 0 2 4 = 0 ∧ bd2 9 1 3 2 = 0 := by sorry
