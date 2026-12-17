-- Prove2me | Theorems.hex_95.hex_70.Thm_UpperTheory_Gal_LocalSmoothExtension_transPull_of
-- name    : UpperTheory.Gal.LocalSmoothExtension.transPull_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:34.617059+00:00
-- url     : https://prove2.me/theorems/95701421-df5b-5556-beab-27e8be993044
-- title:
--   Local Smooth Extension: trans Pull of
-- statement:
--   The Local Smooth Extension construction uses the trans Pull of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PTransPull.lean#L18-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PTransPull.lean#L18-L73

import Mathlib
import Definitions.hex_9b.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_SigmaSplit
import Definitions.hex_7a.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PTransPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.LocalSmoothExtension
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo (IsTrans TIso)

theorem UpperTheory.Gal.LocalSmoothExtension.transPull_of :
    HomEx → PolPull → TatePull → TransPull := by sorry
