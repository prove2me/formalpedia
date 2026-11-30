-- Prove2me | Theorems.hex_6f.hex_8a.Thm_P2M_PositivityTheory_KB_TwSMInt2_mt_mul__2c9198c53b30
-- name    : P2M_PositivityTheory_KB_TwSMInt2_mt_mul__2c9198c53b30
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:51.432648+00:00
-- url     : https://prove2.me/theorems/6f8a099b-4359-58c2-81d4-bbc84a103326
-- title:
--   P2 M Positivity Theory KB Tw SMInt2 mt mul  2c9198c53b30: P2 M Positivity Theory KB Tw SMInt2 mt mul  2c9198c53b30
-- statement:
--   The P2 M Positivity Theory KB Tw SMInt2 mt mul  2c9198c53b30 construction uses the P2 M Positivity Theory KB Tw SMInt2 mt mul  2c9198c53b30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IntegralMomentReduction/MtInvUpper.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IntegralMomentReduction/MtInvUpper.lean#L37-L37

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
import Definitions.hex_68.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_EntryMulLe
import Definitions.hex_14.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ConeStep
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal
import Definitions.hex_be.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_MtInvUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwSMInt2
open PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}

theorem P2M_PositivityTheory_KB_TwSMInt2_mt_mul__2c9198c53b30 (a b : G ι N) (w : ι) : mt (a * b) w = mt a w * mt b w := by sorry

alias «PositivityTheory».«KB».«TwSMInt2».«mt_mul'» := P2M_PositivityTheory_KB_TwSMInt2_mt_mul__2c9198c53b30
