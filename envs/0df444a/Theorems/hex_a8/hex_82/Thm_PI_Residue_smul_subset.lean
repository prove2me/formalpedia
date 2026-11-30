-- Prove2me | Theorems.hex_a8.hex_82.Thm_PI_Residue_smul_subset
-- name    : PI.Residue.smul_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:20:01.322484+00:00
-- url     : https://prove2.me/theorems/a8821c44-9f75-54ca-8772-f365299adfe2
-- title:
--   Residue: smul subset
-- statement:
--   The Residue construction uses the smul subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ResidueLatticeCount/MemSmulNormLeOne.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ResidueLatticeCount/MemSmulNormLeOne.lean#L41-L44

import Mathlib
import Definitions.hex_03.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_UnitPreserving
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ResidueLatticeCount_MemSmulNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace NumberField.Units MeasureTheory
open scoped ENNReal Classical Pointwise
noncomputable section
open PI PI.Residue
variable (K : Type) [Field K] [NumberField K]

theorem PI.Residue.smul_subset : cHalf K • normLeOne K ⊆ normLeOne K := by sorry
