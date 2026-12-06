-- Prove2me | Theorems.hex_4f.hex_60.Thm_GlobalTheory_LKCountPoint_twCent_prod
-- name    : GlobalTheory.LKCountPoint.twCent_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:50:54.469611+00:00
-- url     : https://prove2.me/theorems/4f601706-7ec2-5f2b-8398-0492a71da77d
-- title:
--   LKCount Point: tw Cent prod
-- statement:
--   The LKCount Point construction uses the tw Cent prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOpenCompact.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOpenCompact.lean#L58-L64

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_b3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolConjEqOneOfMassCNeZero
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_f6.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetFoldIntermediateSubgroupStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassNeZeroOfMemSupportStatement
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_BCT_OrbProd_twCent_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCountPoint
variable {G₁ G₂ : Type} [Group G₁] [Group G₂]

theorem GlobalTheory.LKCountPoint.twCent_prod (θ₁ : G₁ →* G₁) (θ₂ : G₂ →* G₂) (a : G₁) (b : G₂) :
    GlobalTheory.BCT.twCent (θ₁.prodMap θ₂) (a, b) = (GlobalTheory.BCT.twCent θ₁ a).prod (GlobalTheory.BCT.twCent θ₂ b) := by sorry
