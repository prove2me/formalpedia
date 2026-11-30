-- Prove2me | Theorems.hex_9b.hex_90.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_reps_sum
-- name    : Formalism.L2.PairingIndexBounds.Eq.Sq.reps_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:29:22.597142+00:00
-- url     : https://prove2.me/theorems/9b903a1b-21b0-5609-8de7-5aaa64462e4f
-- title:
--   Sq: reps sum
-- statement:
--   The Sq construction uses the reps sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L37-L73

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Eq.Sq.reps_sum {Λ Λ' A A' : AddSubgroup V} (hm : ∀ x, x ∈ A → x ∈ A' → x ∈ Λ)
    (hd : ∀ x ∈ Λ, ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ ∧ b ∈ Λ ∧ x = a + b)
    (hd' : ∀ x ∈ Λ', ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ' ∧ b ∈ Λ' ∧ x = a + b)
    {R R' : Finset V} (hR : IsReps Λ (Λ' ⊓ A) R) (hR' : IsReps Λ (Λ' ⊓ A') R') :
    IsReps Λ Λ' ((R ×ˢ R').image fun p => p.1 + p.2) ∧
      ∀ p ∈ R ×ˢ R', ∀ q ∈ R ×ˢ R', p.1 + p.2 = q.1 + q.2 → p = q := by sorry
