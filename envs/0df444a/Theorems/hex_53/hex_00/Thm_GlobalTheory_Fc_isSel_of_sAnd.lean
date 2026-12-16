-- Prove2me | Theorems.hex_53.hex_00.Thm_GlobalTheory_Fc_isSel_of_sAnd
-- name    : GlobalTheory.Fc.isSel_of_sAnd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:57:15.063631+00:00
-- url     : https://prove2.me/theorems/5300a376-d210-56bd-81d0-87e38cfe9a9c
-- title:
--   Fc: is Sel of s And
-- statement:
--   The Fc construction uses the is Sel of s And property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsClassSelOfRowL.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsClassSelOfRowL.lean#L23-L28

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_e8.hex_50.Def_Development_AutomorphicArithmetic_CharacterBoxes_HostOfField
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrimeUnconditional
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallPrimeOneOfPrimesRel
import Definitions.hex_90.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitOfPoints
import Definitions.hex_da.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightWindowRequirementHostOfPoint
import Definitions.hex_a9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowShareRequirementClosedFormProofStatement
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatumStatement
import Definitions.hex_81.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasWithDutyWallAndChoices
import Definitions.hex_27.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FixAndWinOfNumAt
import Definitions.hex_20.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesEqMassesOfUnfold
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayerParametersAdmissible
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
import Definitions.hex_85.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwGoodOneSetDiv
import Definitions.hex_f9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsClassSelOfRowL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Fc

theorem GlobalTheory.Fc.isSel_of_sAnd {Bd : BdT} {Q R : V4.Slot} {Lk : LkT Bd} {E : Par → BdP Bd} {𝒜 : FamClass} {σ : RawSel Bd 𝒜}
    (s : IsSel (sAnd Q R) Lk E 𝒜 σ) : IsSel Q Lk E 𝒜 σ := by sorry
