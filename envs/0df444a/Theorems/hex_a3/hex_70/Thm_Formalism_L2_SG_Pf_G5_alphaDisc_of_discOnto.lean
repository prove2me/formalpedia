-- Prove2me | Theorems.hex_a3.hex_70.Thm_Formalism_L2_SG_Pf_G5_alphaDisc_of_discOnto
-- name    : Formalism.L2.SG.Pf.G5.alphaDisc_of_discOnto
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:09:09.519717+00:00
-- url     : https://prove2.me/theorems/a370de74-410f-4970-9e25-d124c47866eb
-- title:
--   G5: alpha Disc of disc Onto
-- statement:
--   The G5 construction uses the alpha Disc of disc Onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DiagonalFormCounting.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DiagonalFormCounting.lean#L53-L58

import Mathlib
import Definitions.hex_49.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscOnto
import Definitions.hex_10.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PhiCountingHolds
import Definitions.hex_96.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscriminantGroupCounts
import Definitions.hex_60.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiagonalFormCounting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix
open scoped Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G5
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt

theorem Formalism.L2.SG.Pf.G5.alphaDisc_of_discOnto (hD : DiscOnto) : AlphaDisc := by sorry
