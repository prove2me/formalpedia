-- Prove2me | Theorems.hex_bd.hex_f2.Thm_PI_InfTypeCharW_exists_ext
-- name    : PI.InfTypeCharW.exists_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:56:21.742842+00:00
-- url     : https://prove2.me/theorems/bdf2efa9-87d4-5400-a088-cec85fd955e0
-- title:
--   Inf Type Char W: exists ext
-- statement:
--   The Inf Type Char W construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfinityTypeCharacter/ExtensionEmbeddingAlgebraMap.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfinityTypeCharacter/ExtensionEmbeddingAlgebraMap.lean#L26-L36

import Mathlib
import Definitions.hex_c5.hex_ac.Def_Formalism_PeriodIntegrals_InfTypeChar
import Definitions.hex_e0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ExtensionEmbeddingAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.InfTypeCharW
variable {L : Type} [Field L] [NumberField L]

theorem PI.InfTypeCharW.exists_ext (φ : L →+* ℂ) : ∃ ι : (InfinitePlace.mk φ).Completion →+* ℂ,
    Continuous ι ∧ ∀ k : L, ι (algebraMap L _ k) = φ k := by sorry
