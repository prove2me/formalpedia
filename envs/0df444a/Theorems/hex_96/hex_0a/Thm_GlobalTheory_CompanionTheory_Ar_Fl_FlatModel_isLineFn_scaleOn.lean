-- Prove2me | Theorems.hex_96.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_isLineFn_scaleOn
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.isLineFn_scaleOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:47:58.796068+00:00
-- url     : https://prove2.me/theorems/960ae3fc-9788-5aa1-918b-7d0b6bd619f1
-- title:
--   Flat Model: is Line Fn scale On
-- statement:
--   The Flat Model construction uses the is Line Fn scale On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L121-L138

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}

theorem GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.isLineFn_scaleOn (Z : Set (Xo.XF c)) (ha : a ≠ 0) (h : IsLineFn U τ φ) : IsLineFn U τ (scaleOn Z a φ) := by sorry
