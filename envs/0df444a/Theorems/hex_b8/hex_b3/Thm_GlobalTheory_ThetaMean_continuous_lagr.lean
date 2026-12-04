-- Prove2me | Theorems.hex_b8.hex_b3.Thm_GlobalTheory_ThetaMean_continuous_lagr
-- name    : GlobalTheory.ThetaMean.continuous_lagr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:27:11.821908+00:00
-- url     : https://prove2.me/theorems/b8b3b79c-ee13-5329-a1c7-5ebfe933a455
-- title:
--   Theta Mean: continuous lagr
-- statement:
--   The Theta Mean construction uses the continuous lagr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SiegelWeilAnisotropicUnitary.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SiegelWeilAnisotropicUnitary.lean#L35-L41

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SiegelWeilAnisotropicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaMean
variable {D : D7} {A B : HSp D}

theorem GlobalTheory.ThetaMean.continuous_lagr : Continuous (lagr A B) := by sorry
