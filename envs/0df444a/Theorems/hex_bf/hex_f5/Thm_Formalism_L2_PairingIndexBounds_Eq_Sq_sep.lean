-- Prove2me | Theorems.hex_bf.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_sep
-- name    : Formalism.L2.PairingIndexBounds.Eq.Sq.sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:58:06.340454+00:00
-- url     : https://prove2.me/theorems/bff5c431-01e1-4f46-a00d-d70da637eb90
-- title:
--   Sq: sep
-- statement:
--   The Sq construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L22-L35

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

theorem Formalism.L2.PairingIndexBounds.Eq.Sq.sep {Λ A A' : AddSubgroup V} (hm : ∀ x, x ∈ A → x ∈ A' → x ∈ Λ)
    (hd : ∀ x ∈ Λ, ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ ∧ b ∈ Λ ∧ x = a + b)
    {u u' : V} (hu : u ∈ A) (hu' : u' ∈ A') (h : u + u' ∈ Λ) : u ∈ Λ ∧ u' ∈ Λ := by sorry
