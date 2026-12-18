-- Prove2me | Theorems.hex_d4.hex_0c.Thm_GlobalTheory_FirstOrderSiegel_isLocalRing_tsze
-- name    : GlobalTheory.FirstOrderSiegel.isLocalRing_tsze
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T04:08:05.550825+00:00
-- url     : https://prove2.me/theorems/d40cc693-5a18-53e4-a520-1cd3da0e5dc0
-- title:
--   First Order Siegel: is Local Ring tsze
-- statement:
--   The First Order Siegel construction uses the is Local Ring tsze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPointLiftsToDualNumbers.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPointLiftsToDualNumbers.lean#L29-L32

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_ef.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyClassifiesPrincipalAlgClosedStatement
import Definitions.hex_24.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalSiegelObjectGlueArtinFibreProductStatement
import Definitions.hex_ce.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectDeterminedOverArtinianPinchStatement
import Definitions.hex_6d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyTangentBoundNonconstantStatement
import Definitions.hex_81.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFirstOrderTangentPointSmoothStatement
import Definitions.hex_75.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialSquareZeroExtensionPullbackStatement
import Definitions.hex_c3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectTangentShiftConstancyDirectionIsoStatement
import Definitions.hex_45.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPointLiftsToDualNumbers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.FirstOrderSiegel
open GlobalTheory.SiegelPullComp GlobalTheory.SiegelRingChange
variable {h k : ℕ}

theorem GlobalTheory.FirstOrderSiegel.isLocalRing_tsze (K : Type) [Field K] (r : ℕ) : IsLocalRing (TrivSqZeroExt K (Fin r → K)) := by sorry
