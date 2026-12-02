-- Prove2me | Theorems.hex_93.hex_2b.Thm_Formalism_MainNotions_RT_PeriodPointConditions_stmtFT1_of_stmtF
-- name    : Formalism.MainNotions.RT.PeriodPointConditions.stmtFT1_of_stmtF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:43.907643+00:00
-- url     : https://prove2.me/theorems/932bb5c9-c04a-557f-961a-5447b1465ae4
-- title:
--   Period Point Conditions: stmt FT1 of stmt F
-- statement:
--   The Period Point Conditions construction uses the stmt FT1 of stmt F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/StatementFT/PeriodPointConditions.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/StatementFT/PeriodPointConditions.lean#L100-L102

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT Formalism.MainNotions.RT.PeriodPointConditions
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [local instance] MemberForms.clsPFin
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.RT.PeriodPointConditions.stmtFT1_of_stmtF {𝒪 : LiftErrorLocal.ObjClass} {H : WeightAlgebra.KHyp} {C2h A2 CR CRd C1 C2 C3 CA CD CH : ℝ}
    (h : LiftErrorLocal.KudlaFamilyStatement 𝒪 H C2h A2 CR CRd C1 C2 C3 CA CD Fm CH) : LiftErrorFamilyInClassOfChainIntegrality Fm 𝒪 H C2h A2 CR CRd C1 C2 C3 CA CD CH := by sorry
