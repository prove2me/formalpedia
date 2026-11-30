-- Prove2me | Theorems.hex_85.hex_34.Thm_hasDerivAt_herglotzVec_comp
-- name    : hasDerivAt_herglotzVec_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:38.235132+00:00
-- url     : https://prove2.me/theorems/8534ceac-cb49-5071-a857-fc497b0abb18
-- title:
--   has Deriv At herglotz Vec comp: has Deriv At herglotz Vec comp
-- statement:
--   Derivative of the Herglotz vector along a curve:
--   `d/dθ f(γ θ) = -(ik/2)(γ' S* f + conj γ' (S f + u e₀))`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9009-L9026
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9009-L9026

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem hasDerivAt_herglotzVec_comp (k : ℝ) (a : CircFun) {γ : ℝ → ℂ} {γ' : ℂ} {θ : ℝ}
    (hγ : HasDerivAt γ γ' θ) :
    HasDerivAt (fun t => herglotzVec k a (γ t))
      ((-(I * k / 2)) • (γ' • shiftAdj (herglotzVec k a (γ θ)) +
        conj γ' • (shift (herglotzVec k a (γ θ)) + herglotzWave k a (γ θ) • e0))) θ := by sorry
