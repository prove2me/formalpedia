-- Prove2me | Theorems.hex_91.hex_b2.Thm_SpatialZ2GibbsBridgeV2_coupled_L2_ising_parity_block_identity
-- name    : SpatialZ2GibbsBridgeV2.coupled_L2_ising_parity_block_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:51:12.523589+00:00
-- url     : https://prove2.me/theorems/91b22187-037e-5c19-ad9a-7be0fa322376
-- title:
--   Coupled L2 ising parity block identity
-- statement:
--   Lean Ref. 4.4: Exact 4x4 matrix parity-block diagonalization & determinant for coupled L=2 Ising slice (cleared by `g^2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialZ2GibbsBridgeV2.coupled_L2_ising_parity_block_identity` from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L1386-L1523

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.coupled_L2_ising_parity_block_identity (a b g : Int) :
    let Kt := dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)
    let g2 := g * g
    let g4 := g2 * g2
    let d_pp := (a * a + b * b) * g4
    let d_pm := a * a + b * b
    let off_e := 2 * a * b * g2
    let ev_o1 := (a * a - b * b) * g4
    let ev_o2 := a * a - b * b
    (dot 4 l2Ep1 (matVec 4 Kt l2Em1) = 0 ∧
     dot 4 l2Ep1 (matVec 4 Kt l2Em2) = 0 ∧
     dot 4 l2Ep2 (matVec 4 Kt l2Em1) = 0 ∧
     dot 4 l2Ep2 (matVec 4 Kt l2Em2) = 0) ∧
    (∀ i, i < 4 →
      matVec 4 Kt l2Ep1 i = d_pp * l2Ep1 i + off_e * l2Ep2 i ∧
      matVec 4 Kt l2Ep2 i = off_e * l2Ep1 i + d_pm * l2Ep2 i) ∧
    (∀ i, i < 4 →
      matVec 4 Kt l2Em1 i = ev_o1 * l2Em1 i ∧
      matVec 4 Kt l2Em2 i = ev_o2 * l2Em2 i) ∧
    (d_pp * d_pm - off_e * off_e = (a * a - b * b) * (a * a - b * b) * g4) := by sorry
