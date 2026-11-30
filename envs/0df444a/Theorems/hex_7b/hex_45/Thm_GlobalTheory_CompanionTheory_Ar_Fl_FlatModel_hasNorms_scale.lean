-- Prove2me | Theorems.hex_7b.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_hasNorms_scale
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.hasNorms_scale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:47:48.036594+00:00
-- url     : https://prove2.me/theorems/7b459b97-86bf-47a3-b42a-0ae3a37dbd7b
-- title:
--   Flat Model: has Norms scale
-- statement:
--   The Flat Model construction uses the has Norms scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L47-L60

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

theorem GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.hasNorms_scale (ha : a ≠ 0) (hl : IsLineFn U τ φ) {N : LogNorms c.F} (h : HasNorms U τ φ N) :
    HasNorms U τ (scale a φ)
      ⟨fun s => (LogNorms.ofElt a).inf s + N.inf s, fun p κ => (LogNorms.ofElt a).fin p κ + N.fin p κ⟩ := by sorry
