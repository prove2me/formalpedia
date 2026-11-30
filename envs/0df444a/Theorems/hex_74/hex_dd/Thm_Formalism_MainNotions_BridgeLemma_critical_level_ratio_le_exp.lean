-- Prove2me | Theorems.hex_74.hex_dd.Thm_Formalism_MainNotions_BridgeLemma_critical_level_ratio_le_exp
-- name    : Formalism.MainNotions.BridgeLemma.critical_level_ratio_le_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:00:01.161343+00:00
-- url     : https://prove2.me/theorems/74ddf493-e007-4757-bc15-d71586417ed5
-- title:
--   Bridge Lemma: critical level ratio le exp
-- statement:
--   The Bridge Lemma construction uses the critical level ratio le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyCriticalLevelLowerBound.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyCriticalLevelLowerBound.lean#L34-L45

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset

theorem Formalism.MainNotions.BridgeLemma.critical_level_ratio_le_exp {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT C1 : ℝ} (h40 : 40 ≤ Cl)
    (hC1 : Real.exp (3 / 4) ≤ C1) : LocalBesselAndTopKernel.SecondBoundHyp D large₂ C0 C' Cl Cg cb Cu cT CT C1 := by sorry
