-- Prove2me | Theorems.hex_8e.hex_74.Thm_UpperTheory_N_withDc_dc
-- name    : UpperTheory.N.withDc_dc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:13:56.974096+00:00
-- url     : https://prove2.me/theorems/8e74856d-a698-5d22-9c01-29cb8d89a8ed
-- title:
--   N: with Dc dc
-- statement:
--   The N construction uses the with Dc dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ConclusionSplitOfHub.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ConclusionSplitOfHub.lean#L30-L31

import Mathlib
import Definitions.hex_07.hex_69.Def_Development_AutomorphicArithmetic_ResidueCharacters_LiftExponentAdmissibleColsRowsOfCrystalline
import Definitions.hex_e4.hex_0b.Def_Development_AutomorphicArithmetic_ResidueCharacters_BlockConditionAtPlacesOfJumpWindow
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsLengthAdmissibleOfNonzeroJumps
import Definitions.hex_ce.hex_01.Def_Development_AutomorphicArithmetic_ResidueCharacters_AmbOfSetPt
import Definitions.hex_a9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPlacesDeclared
import Definitions.hex_dc.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointConditionsRangeBound
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpWindowOfJumpSetsStatement
import Definitions.hex_b5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientConditionsAtGoodStatement
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleAtGoodPointsOfCoefRingTakenAtLiveStatement
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoFiniteTrivialRepUnramifiedColumnPlacesAStatement
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointConditionsOfPointGaloisRepFamiliesStatement
import Definitions.hex_94.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAwayStatement
import Definitions.hex_cc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAboveStatement
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualAbsIrredGoodPointOfResidualIrred
import Definitions.hex_ae.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCaseBoundAtPointOfAdmittedItemsStatement
import Definitions.hex_a8.hex_47.Def_Development_AutomorphicArithmetic_ResidueCharacters_ConclusionSplitOfHub
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
open Classical

theorem UpperTheory.N.withDc_dc {D : D7} (X : KillingConditions.HubData D) (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) : (withDc X i dc).dc i = dc := by sorry
