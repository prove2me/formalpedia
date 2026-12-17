-- Prove2me | Theorems.hex_c9.hex_3e.Thm_UpperTheory_Gal_W2_pkInj_of
-- name    : UpperTheory.Gal.W2.pkInj_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:05.637431+00:00
-- url     : https://prove2.me/theorems/c93e1df1-8806-53e9-84d9-517c24c1e475
-- title:
--   W2: pk Inj of
-- statement:
--   The W2 construction uses the pk Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkInj.lean#L257-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkInj.lean#L257-L279

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Definitions.hex_f3.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPkInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2
noncomputable section
open UpperTheory.Gal.W2.PeriodInjective

theorem UpperTheory.Gal.W2.pkInj_of :
    UpperTheory.Gal.W2.MemDual → UpperTheory.Gal.W2.EmbAll → UpperTheory.Gal.W2.PkInj := by sorry
