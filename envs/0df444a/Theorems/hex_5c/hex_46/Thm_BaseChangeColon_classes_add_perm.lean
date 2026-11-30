-- Prove2me | Theorems.hex_5c.hex_46.Thm_BaseChangeColon_classes_add_perm
-- name    : BaseChangeColon.classes_add_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:24:43.068861+00:00
-- url     : https://prove2.me/theorems/5c4645f3-6f9b-42ac-8d5f-1707b1bc48b5
-- title:
--   Base Change Colon: classes add perm
-- statement:
--   The Base Change Colon construction uses the classes add perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L39-L43

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.classes_add_perm (cls : σ → G) (ν μ : σ →₀ ℕ) (Q : List G) :
    (((ν + μ).toMultiset.map cls).toList ++ Q).Perm
      ((ν.toMultiset.map cls).toList ++ ((μ.toMultiset.map cls).toList ++ Q)) := by sorry
