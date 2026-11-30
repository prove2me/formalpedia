-- Prove2me | Theorems.hex_81.hex_81.Thm_UpperTheory_V_AlgebraTools_exists_kernel_vector
-- name    : UpperTheory.V.AlgebraTools.exists_kernel_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:27:55.316058+00:00
-- url     : https://prove2.me/theorems/8181fb4c-6b0c-5c32-b94e-924f3f48ddd2
-- title:
--   Algebra Tools: exists kernel vector
-- statement:
--   The Algebra Tools construction uses the exists kernel vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetField.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaDetField.lean#L21-L39

import Mathlib
import Definitions.hex_20.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDetField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.exists_kernel_vector :
    ∀ (K : Type) [Field K] (V : ValuationSubring K) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (z : Matrix ι ι K) (m : ι → K), z.mulVec m = 0 → z.det = 0 →
      ∃ (c : ι) (l : ι → K), l c = 1 ∧ (∀ j, l j ∈ V) ∧ z.mulVec l = 0 ∧ ∀ j, m j = l j * m c := by sorry
