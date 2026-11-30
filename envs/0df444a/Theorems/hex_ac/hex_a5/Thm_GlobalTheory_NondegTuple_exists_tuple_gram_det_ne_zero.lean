-- Prove2me | Theorems.hex_ac.hex_a5.Thm_GlobalTheory_NondegTuple_exists_tuple_gram_det_ne_zero
-- name    : GlobalTheory.NondegTuple.exists_tuple_gram_det_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:04:18.379796+00:00
-- url     : https://prove2.me/theorems/aca5513d-7dc4-489a-a9d0-6214b0af5984
-- title:
--   Nondeg Tuple: exists tuple gram det ne zero
-- statement:
--   The Nondeg Tuple construction uses the exists tuple gram det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTupleGramDetNeZero.lean#L15-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTupleGramDetNeZero.lean#L15-L44

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTupleGramDetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.NondegTuple

theorem GlobalTheory.NondegTuple.exists_tuple_gram_det_ne_zero :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ a : ℕ, a ≤ n → ∃ X0 : Fin a → Fin n → E, (gramE σ J X0).det ≠ 0 ∧
        ∀ i j, σ (gramE σ J X0 j i) = gramE σ J X0 i j := by sorry
