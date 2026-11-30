-- Prove2me | Theorems.hex_a5.hex_d4.Thm_herglotz_qform_eq
-- name    : herglotz_qform_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:39:34.216798+00:00
-- url     : https://prove2.me/theorems/a5d4cb03-730f-465b-b04b-c8e1972cbdd4
-- title:
--   herglotz qform eq: herglotz qform eq
-- statement:
--   Conversion of the positive definite boundary matrix of Herglotz waves into the boundary
--   inequality for the Herglotz wave of the combined density.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2620-L2651
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2620-L2651

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotz_qform_eq (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (k : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (C : ℝ) {m : ℕ} (a : Fin m → CircFun) (c : Fin m → ℂ) :
    qform (bdMat (fun i => trc F (herglotzWave k (a i)) r)
        (fun i => bdDer F (herglotzWave k (a i)) r) C) c =
      -(∫ θ in (0 : ℝ)..(2 * π),
            conj (herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))) *
              (fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (-I * dAng F r θ) -
                I * fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (dAng F r θ))).re -
        C * ∫ θ in (0 : ℝ)..(2 * π),
            ‖herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))‖ ^ 2 := by sorry
