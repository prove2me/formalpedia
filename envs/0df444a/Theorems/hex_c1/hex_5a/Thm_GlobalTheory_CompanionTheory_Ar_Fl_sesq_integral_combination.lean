-- Prove2me | Theorems.hex_c1.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Fl_sesq_integral_combination
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.sesq_integral_combination
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:38.807328+00:00
-- url     : https://prove2.me/theorems/c15a000b-ed75-5d3c-8878-48710e014436
-- title:
--   Fl: sesq integral combination
-- statement:
--   The Fl construction uses the sesq integral combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DCompl.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DCompl.lean#L110-L118

import Definitions.hex_57.hex_c4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DBlock
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisStatement
import Definitions.hex_a0.hex_50.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DCompl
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.sesq_integral_combination (D : Datum H) {p : ℕ} (x' : Fin p → D.La) (d : Fin p → 𝓞 E) (b : Fin p) :
    sesq D (x' b) (∑ a, d a • x' a) = ∑ a, gramE D x' b a * IsCMField.complexConj E (d a : E) := by sorry
