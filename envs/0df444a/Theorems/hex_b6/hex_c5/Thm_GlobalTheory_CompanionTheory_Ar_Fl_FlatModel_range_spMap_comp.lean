-- Prove2me | Theorems.hex_b6.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_range_spMap_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.range_spMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:14.242151+00:00
-- url     : https://prove2.me/theorems/b6c5e26d-e1d2-4458-87b0-be04026b39ad
-- title:
--   Flat Model: range sp Map comp
-- statement:
--   The Flat Model construction uses the range sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L116-L119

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

theorem GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.range_spMap_comp {F F' : Type} [Field F] [Field F'] (f : F →+* F') (y : Sp F ⟶ Xo.XF c) :
    Set.range (spMap f ≫ y) = Set.range y := by sorry
