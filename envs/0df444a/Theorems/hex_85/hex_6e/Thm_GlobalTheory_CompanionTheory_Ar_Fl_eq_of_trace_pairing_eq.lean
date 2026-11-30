-- Prove2me | Theorems.hex_85.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Fl_eq_of_trace_pairing_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.eq_of_trace_pairing_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:46:19.511844+00:00
-- url     : https://prove2.me/theorems/856e139a-e3b9-5126-8a8d-88936b1eba4e
-- title:
--   Fl: eq of trace pairing eq
-- statement:
--   The Fl construction uses the eq of trace pairing eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SesqSesquilinearSkewHermitian.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SesqSesquilinearSkewHermitian.lean#L17-L20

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

theorem GlobalTheory.CompanionTheory.Ar.Fl.eq_of_trace_pairing_eq {z w : E} (h : ∀ c : 𝓞 E, Algebra.trace ℚ E ((c : E) * z) = Algebra.trace ℚ E ((c : E) * w)) :
    z = w := by sorry
