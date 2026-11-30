-- Prove2me | Theorems.hex_b2.hex_45.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cpt_U
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.cpt_U
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:59:21.193101+00:00
-- url     : https://prove2.me/theorems/b245ba17-487c-5170-9be8-079cdc256fb0
-- title:
--   Pk: cpt U
-- statement:
--   The Pk construction uses the cpt U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/ContVal.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/ContVal.lean#L35-L45

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_9b.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_ContVal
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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.cpt_U : IsCompact {A : SpecialLinearGroup (Fin N) ℂ |
    (A : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ} := by sorry
