-- Prove2me | Theorems.hex_87.hex_3b.Thm_UpperTheory_Gal_InertialTypesAlt_hcPair
-- name    : UpperTheory.Gal.InertialTypesAlt.hcPair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T04:10:47.531843+00:00
-- url     : https://prove2.me/theorems/873b99ef-dabe-5c7a-9d63-7f52a7be1ce7
-- title:
--   Inertial Types Alt: hc Pair
-- statement:
--   The Inertial Types Alt construction uses the hc Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PHcPair.lean#L123-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PHcPair.lean#L123-L149

import Definitions.hex_38.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_SuppBCOfMix
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldZeroAndAddStatement
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsIrrCharAddStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldInductionIrreducibleStatement
import Definitions.hex_92.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingAddNatPosSymmStatement
import Definitions.hex_e7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsIsCharEqAddOfPairNeZeroStatement
import Definitions.hex_e1.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_StarVirtualCharacterEqApplyInvStatement
import Definitions.hex_53.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PHcPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BI GlobalTheory.Shin
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt

theorem UpperTheory.Gal.InertialTypesAlt.hcPair : HcChar → HcOne → HcPair := by sorry
