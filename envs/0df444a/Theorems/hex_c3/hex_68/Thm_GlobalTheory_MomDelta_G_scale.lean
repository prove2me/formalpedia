-- Prove2me | Theorems.hex_c3.hex_68.Thm_GlobalTheory_MomDelta_G_scale
-- name    : GlobalTheory.MomDelta.G_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:16:05.971735+00:00
-- url     : https://prove2.me/theorems/c368d47f-f16f-56bf-948f-5a76ba00288a
-- title:
--   Mom Delta: G scale
-- statement:
--   The Mom Delta construction uses the G scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DiscOneScaleRatioIdealRingAlgebraicUnit.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DiscOneScaleRatioIdealRingAlgebraicUnit.lean#L37-L46

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRingEquivApplyEqMulOfTranscendental
import Definitions.hex_cc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEqStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomDelta
open GlobalTheory.MomOne

theorem GlobalTheory.MomDelta.G_scale (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (k : ℕ) :
    L.G k = c ^ k * (scalePair L c hc).G k := by sorry
