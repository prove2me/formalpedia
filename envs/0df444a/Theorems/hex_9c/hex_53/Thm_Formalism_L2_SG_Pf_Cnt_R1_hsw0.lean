-- Prove2me | Theorems.hex_9c.hex_53.Thm_Formalism_L2_SG_Pf_Cnt_R1_hsw0
-- name    : Formalism.L2.SG.Pf.Cnt.R1.hsw0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:24:13.60271+00:00
-- url     : https://prove2.me/theorems/9c538ba6-7162-5112-8f67-e48d61145d27
-- title:
--   R1: hsw0
-- statement:
--   The R1 construction uses the hsw0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SemidefG.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SemidefG.lean#L19-L19

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_2d.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
import Definitions.hex_83.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) {r : ℕ}

theorem Formalism.L2.SG.Pf.Cnt.R1.hsw0 {x y : S.V} (h : S.hT x y = 0) : S.hT y x = 0 := by sorry
