-- Prove2me | Theorems.hex_bd.hex_07.Thm_Auto_fourierDiagonalRealEven
-- name    : Auto.fourierDiagonalRealEven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:07.325699+00:00
-- url     : https://prove2.me/theorems/bd072779-badc-48bd-9273-eee9fe44a0a2
-- title:
--   Auto: fourier Diagonal Real Even
-- statement:
--   For a real coordinate-symmetric two-dimensional function, its Fourier transform on the
--   anti-diagonal is real and even.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2248-L2285
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2248-L2285

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.fourierDiagonalRealEven (Psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2), Psi u = Psi (aux_swapTwo u)) :
    (∀ xi : ℝ, ∃ r : ℝ,
      FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![xi, -xi]) = r) ∧
    ∀ xi : ℝ,
      FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![-xi, xi]) =
      FourierTransform.fourier (fun u => (Psi u : ℂ))
        (WithLp.toLp 2 ![xi, -xi]) := by sorry
