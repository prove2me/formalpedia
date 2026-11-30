-- Prove2me | Theorems.hex_db.hex_3c.Thm_herglotz_posDef
-- name    : herglotz_posDef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:39:00.44166+00:00
-- url     : https://prove2.me/theorems/db3c66a8-88dc-536c-8444-a20dafd42bb8
-- title:
--   herglotz pos Def: herglotz pos Def
-- statement:
--   **Herglotz approximation at a fixed radius.** If the boundary matrix of `φ_1, …, φ_m` at
--   radius `r < r_*` is positive definite and each `φ_i` solves the Helmholtz equation in `Ω_{r_*}`,
--   then Herglotz waves `u_{a_i}` have positive definite boundary matrix too.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2520-L2616
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2520-L2616

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotz_posDef (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {m : ℕ} (φ : Fin m → ℂ → ℂ)
    (hφ : ∀ i, IsHelmholtzOn k (φ i) (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) (C : ℝ)
    (hpos : ∀ c : Fin m → ℂ, c ≠ 0 →
      0 < qform (bdMat (fun i => trc F (φ i) r) (fun i => bdDer F (φ i) r) C) c) :
    ∃ a : Fin m → CircFun, ∀ c : Fin m → ℂ, c ≠ 0 →
      0 < qform (bdMat (fun i => trc F (herglotzWave k (a i)) r)
        (fun i => bdDer F (herglotzWave k (a i)) r) C) c := by sorry
