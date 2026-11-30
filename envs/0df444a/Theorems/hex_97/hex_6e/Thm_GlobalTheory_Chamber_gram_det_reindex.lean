-- Prove2me | Theorems.hex_97.hex_6e.Thm_GlobalTheory_Chamber_gram_det_reindex
-- name    : GlobalTheory.Chamber.gram_det_reindex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:39:14.451165+00:00
-- url     : https://prove2.me/theorems/976e5445-34c9-44d2-a478-9f35029c3aab
-- title:
--   Chamber: gram det reindex
-- statement:
--   The Chamber construction uses the gram det reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GramRootDeterminantErase.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GramRootDeterminantErase.lean#L25-L29

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonalStatement
import Definitions.hex_29.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramDetOptionFormulaStatement
import Definitions.hex_2f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantErase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber

theorem GlobalTheory.Chamber.gram_det_reindex {k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (f : ι → A0 k) : (Matrix.gram ℝ (f ∘ e)).det = (Matrix.gram ℝ f).det := by sorry
