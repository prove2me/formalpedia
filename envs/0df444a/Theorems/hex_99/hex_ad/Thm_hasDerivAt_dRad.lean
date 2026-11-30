-- Prove2me | Theorems.hex_99.hex_ad.Thm_hasDerivAt_dRad
-- name    : hasDerivAt_dRad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:08.818312+00:00
-- url     : https://prove2.me/theorems/99ad2e01-f302-5aee-a559-41c53504eb9d
-- title:
--   has Deriv At d Rad: has Deriv At d Rad
-- statement:
--   The has Deriv At d Rad construction uses the has Deriv At d Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L395-L414
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L395-L414

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem hasDerivAt_dRad (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (θ : ℝ) : HasDerivAt (fun t => dRad G r t) (dMix G r θ) θ := by sorry
