-- Prove2me | Theorems.hex_60.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_inf_unique
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.inf_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:00:29.873305+00:00
-- url     : https://prove2.me/theorems/60b8ce42-4e09-59b0-aaf3-37dd13cd643b
-- title:
--   Flat Model: inf unique
-- statement:
--   The Flat Model construction uses the inf unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsLineFnZero.lean#L62-L66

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

theorem GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.inf_unique {N N' : LogNorms c.F} (h : HasNorms U τ φ N) (h' : HasNorms U τ φ N') (s : c.F →+* ℂ)
    (y : Sp ℂ ⟶ Xo.XF c) (v w Γ Δ) (h1 : IsFramed U τ s y v w)
    (h2 : IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L (under y) v Γ)
    (h3 : IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L (under y) w Δ) : N.inf s = N'.inf s := by sorry
