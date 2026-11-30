-- Prove2me | Theorems.hex_af.hex_5f.Thm_Auto_fourierDerivativeMul
-- name    : Auto.fourierDerivativeMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:46.769935+00:00
-- url     : https://prove2.me/theorems/af5f5406-42bc-57d0-a5d5-a17942677dbe
-- title:
--   Auto: fourier Derivative Mul
-- statement:
--   **Lemma.**
--
--   For a Schwartz function $\phi:\mathbb{R}\to\mathbb{C}$ let
--   $T\phi(x)=\frac{d}{dx} (x \phi(x))|_x$. Then
--   for every $m\ge 0$,
--
--   $$
--   (\widehat{T\phi})^{(m)}(\xi) = -(m (\widehat{\phi})^{(m)}(\xi) + \xi (\widehat{\phi})^{(m+1)}(\xi)).
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L49-L196
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L49-L196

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

theorem Auto.fourierDerivativeMul (phi : SchwartzMap ℝ ℂ) (m : ℕ) (xi : ℝ) :
    iteratedDeriv m
        (FourierTransform.fourier (aux_T (fun x : ℝ ↦ phi x))) xi =
      -((m : ℂ) * iteratedDeriv m
          (FourierTransform.fourier (fun x : ℝ ↦ phi x)) xi +
        (xi : ℂ) * iteratedDeriv (m + 1)
        (FourierTransform.fourier (fun x : ℝ ↦ phi x)) xi) := by sorry
