-- Prove2me | Theorems.hex_d3.hex_69.Thm_NonlocalBochnerDaviesD4MinimalHealing_d2_rank2_complete_classification
-- name    : NonlocalBochnerDaviesD4MinimalHealing.d2_rank2_complete_classification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:02:52.262868+00:00
-- url     : https://prove2.me/theorems/d3696ffd-7335-5127-81dc-278613756b37
-- title:
--   D2 rank2 complete classification
-- statement:
--   ============================================================================ Theorem 13: Exact d = 2 Rank-2 Matrix Classification (Borel B_2 vs span{E_01, E_10}) Computed directly via Mat2 multiplication, adjoint, and commutator over Z[i]: (1) For ANY L = p*E_01 + q*E_10, L^* L is strictly diagonal with real entries |q|^2 >= 0 and |p|^2 >= 0, and for ANY diagonal K_0 = diag(d0, d1), [K_0, E_01] = (d0 - d1)*E_01 and [K_0, E_10] = (d1 - d0)*E_10 lie in V! (2) For V = span_C{sigma_z, E_01}, the three gauge generators G_z = sz^* + sz, G_x = E_01^* + E_01, G_y = i*(E_01^* - E_01) are linearly independent in su(2) (explicit Pauli-coordinate determinant = -2 != 0)! ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.d2_rank2_complete_classification` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L519-L552

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.d2_rank2_complete_classification (pr pi qr qi d0 d1 : Int) :
    let L : Mat2 := ⟨ZI.zero, ⟨pr, pi⟩, ⟨qr, qi⟩, ZI.zero⟩
    let LdL := Mat2.mul (Mat2.dag L) L
    let K0 : Mat2 := ⟨⟨d0, 0⟩, ZI.zero, ZI.zero, ⟨d1, 0⟩⟩
    let E01 : Mat2 := ⟨ZI.zero, ⟨1, 0⟩, ZI.zero, ZI.zero⟩
    let E10 : Mat2 := ⟨ZI.zero, ZI.zero, ⟨1, 0⟩, ZI.zero⟩
    let c01 := Mat2.comm K0 E01
    let c10 := Mat2.comm K0 E10
    -- (1) L^* L is strictly diagonal with nonnegative diagonal entries:
    LdL.m01 = ZI.zero ∧ LdL.m10 = ZI.zero ∧
    LdL.m00 = ⟨qr * qr + qi * qi, 0⟩ ∧ LdL.m11 = ⟨pr * pr + pi * pi, 0⟩ ∧
    0 ≤ LdL.m00.re ∧ 0 ≤ LdL.m11.re ∧
    -- (2) [K_0, E_01] = (d0 - d1)*E_01 and [K_0, E_10] = (d1 - d0)*E_10:
    c01 = ⟨ZI.zero, ⟨d0 - d1, 0⟩, ZI.zero, ZI.zero⟩ ∧
    c10 = ⟨ZI.zero, ZI.zero, ⟨d1 - d0, 0⟩, ZI.zero⟩ ∧
    -- (3) Gauge generators for B_2 = span{sigma_z, E_01} span su(2) (3x3 det = -2 != 0):
    let sz : Mat2 := ⟨⟨1, 0⟩, ZI.zero, ZI.zero, ⟨-1, 0⟩⟩
    let Gz : Mat2 := ⟨ZI.add (Mat2.dag sz).m00 sz.m00, ZI.add (Mat2.dag sz).m01 sz.m01,
                      ZI.add (Mat2.dag sz).m10 sz.m10, ZI.add (Mat2.dag sz).m11 sz.m11⟩
    let Gx : Mat2 := ⟨ZI.add (Mat2.dag E01).m00 E01.m00, ZI.add (Mat2.dag E01).m01 E01.m01,
                      ZI.add (Mat2.dag E01).m10 E01.m10, ZI.add (Mat2.dag E01).m11 E01.m11⟩
    let Gy : Mat2 := ⟨ZI.mulI (ZI.sub (Mat2.dag E01).m00 E01.m00), ZI.mulI (ZI.sub (Mat2.dag E01).m01 E01.m01),
                      ZI.mulI (ZI.sub (Mat2.dag E01).m10 E01.m10), ZI.mulI (ZI.sub (Mat2.dag E01).m11 E01.m11)⟩
    Gz.m00.re * (Gx.m01.re * Gy.m01.im - Gx.m01.im * Gy.m01.re) = -2 := by sorry
