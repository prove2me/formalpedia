-- Prove2me | Theorems.hex_a0.hex_7e.Thm_GlobalTheory_AdjoinStableCommutes_adjoin_stable_and_commutes
-- name    : GlobalTheory.AdjoinStableCommutes.adjoin_stable_and_commutes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:41.764061+00:00
-- url     : https://prove2.me/theorems/a07e7b39-2a72-5192-8d45-9a54461d55f6
-- title:
--   Adjoin Stable Commutes: adjoin stable and commutes
-- statement:
--   The Adjoin Stable Commutes construction uses the adjoin stable and commutes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdjoinStableAndCommutes.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdjoinStableAndCommutes.lean#L6-L41

import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_e3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdjoinStableAndCommutes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdjoinStableCommutes

theorem GlobalTheory.AdjoinStableCommutes.adjoin_stable_and_commutes {E V G : Type} [Field E] [AddCommGroup V] [Module E V]
    (A : Set GlobalTheory.KZ.Letter) (f : GlobalTheory.KZ.Letter → Module.End E V) (W : Submodule E V)
    (g : G → Module.End E V)
    (hW : ∀ T ∈ A, ∀ x ∈ W, f T x ∈ W)
    (hg : ∀ T ∈ A, ∀ (s : G), ∀ x ∈ W, f T (g s x) = g s (f T x)) :
    ∀ Q ∈ Algebra.adjoin E (FreeAlgebra.ι E '' A), ∀ x ∈ W,
      (FreeAlgebra.lift E f Q) x ∈ W ∧
        ∀ s : G, g s ((FreeAlgebra.lift E f Q) x) = (FreeAlgebra.lift E f Q) (g s x) := by sorry
