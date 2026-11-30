-- Prove2me | Theorems.hex_4a.hex_cd.Thm_PositivityTheory_KB_TwSMInt2_sRed_of
-- name    : PositivityTheory.KB.TwSMInt2.sRed_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:20:54.883525+00:00
-- url     : https://prove2.me/theorems/4acd863a-7021-5968-8aa4-22afd6ed7d50
-- title:
--   Tw SMInt2: s Red of
-- statement:
--   The Tw SMInt2 construction uses the s Red of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IntegralMomentReduction/SRedOf.lean#L12-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IntegralMomentReduction/SRedOf.lean#L12-L86

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_f3.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_LocalDecomp
import Definitions.hex_0a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_SRedOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwSMInt2
open MomentRationality MomentRationality.Cz.Red

theorem PositivityTheory.KB.TwSMInt2.sRed_of (hG : SRedGL) : SRed := by sorry
