-- Prove2me | Theorems.hex_8e.hex_54.Thm_UpperTheory_Gal_G3_coverLow_of_cov
-- name    : UpperTheory.Gal.G3.coverLow_of_cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:53:01.971869+00:00
-- url     : https://prove2.me/theorems/8e54bdbe-fe12-5e62-8053-4010b102d949
-- title:
--   G3: cover Low of cov
-- statement:
--   The G3 construction uses the cover Low of cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/CoverLowOfCov.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/CoverLowOfCov.lean#L54-L55

import Definitions.hex_ed.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitDesc
import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
import Definitions.hex_a1.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_CoverLowOfCov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.Gal.Int.Geo PositivityTheory.AutomorphicGaloisHodgeTate.G8
universe u
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3

theorem UpperTheory.Gal.G3.coverLow_of_cov (hC : CoverOf) (hL : LowCov) : CoverLow := by sorry
