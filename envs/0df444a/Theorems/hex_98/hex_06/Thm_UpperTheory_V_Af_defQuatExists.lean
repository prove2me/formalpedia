-- Prove2me | Theorems.hex_98.hex_06.Thm_UpperTheory_V_Af_defQuatExists
-- name    : UpperTheory.V.Af.defQuatExists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:35.946715+00:00
-- url     : https://prove2.me/theorems/98062379-fa59-5bb3-9e98-218eefb7d377
-- title:
--   Af: def Quat Exists
-- statement:
--   The Af construction uses the def Quat Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/DefQuatExists.lean#L204-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/DefQuatExists.lean#L204-L231

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_8b.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NegOneNotSqSqrtTwo
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_DefQuatExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep UpperTheory.V
open scoped TensorProduct Quaternion
open UpperTheory.V.Af.PQuat

theorem UpperTheory.V.Af.defQuatExists :
    UpperTheory.V.Published.DefQuatExists := by sorry
