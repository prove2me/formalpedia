-- Prove2me | Theorems.hex_53.hex_94.Thm_PI_GreenLabelSurjWork_blockUT_reindex
-- name    : PI.GreenLabelSurjWork.blockUT_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:30:46.605115+00:00
-- url     : https://prove2.me/theorems/5394179c-c623-4f96-8c54-c5006dc57c62
-- title:
--   Green Label Surj Work: block UT reindex
-- statement:
--   The Green Label Surj Work construction uses the block UT reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GreenLabelSurjective/Transp.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GreenLabelSurjective/Transp.lean#L28-L32

import Mathlib
import Definitions.hex_40.hex_69.Def_Formalism_PadicSubsetSums_CentralIdempotents_IsConstituent
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_7f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Transp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory Formalism.IrreducibleCountingLemmas.TYPES
open PI PI.GreenLabelSurjWork
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem PI.GreenLabelSurjWork.blockUT_reindex {s : ℕ} (e : ι ≃ κ) (b : κ → Fin s) (M : Matrix ι ι K)
    (h : IsBlockUT K (b ∘ e) M) : IsBlockUT K b (Matrix.reindex e e M) := by sorry
