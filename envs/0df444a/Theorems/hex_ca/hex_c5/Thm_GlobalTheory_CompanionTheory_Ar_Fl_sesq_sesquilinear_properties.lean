-- Prove2me | Theorems.hex_ca.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Fl_sesq_sesquilinear_properties
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.sesq_sesquilinear_properties
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:46:05.960236+00:00
-- url     : https://prove2.me/theorems/cac5b297-2691-51f1-a0b8-1e6de8b9a1aa
-- title:
--   Fl: sesq sesquilinear properties
-- statement:
--   The Fl construction uses the sesq sesquilinear properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SesqSesquilinearSkewHermitian.lean#L65-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SesqSesquilinearSkewHermitian.lean#L65-L112

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.sesq_sesquilinear_properties (D : Datum H) :
    (∀ (a : 𝓞 E) x y, Algebra.trace ℚ E ((a : E) * sesq D x y) = (D.EF (a • x) y : ℚ)) ∧
      (∀ x x' y, sesq D (x + x') y = sesq D x y + sesq D x' y) ∧
      (∀ x y y', sesq D x (y + y') = sesq D x y + sesq D x y') ∧
      (∀ (a : 𝓞 E) x y, sesq D (a • x) y = a * sesq D x y) ∧
      (∀ (a : 𝓞 E) x y, sesq D x (a • y) = IsCMField.complexConj E (a : E) * sesq D x y) ∧
      (∀ x y, sesq D y x = -IsCMField.complexConj E (sesq D x y)) ∧
      ∀ δ ∈ differentIdeal ℤ (𝓞 E), ∀ x y, ∃ b : 𝓞 E, (δ : E) * sesq D x y = b := by sorry
