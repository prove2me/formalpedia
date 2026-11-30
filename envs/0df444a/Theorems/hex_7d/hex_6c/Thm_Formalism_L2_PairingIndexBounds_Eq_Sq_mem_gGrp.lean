-- Prove2me | Theorems.hex_7d.hex_6c.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_mem_gGrp
-- name    : Formalism.L2.PairingIndexBounds.Eq.Sq.mem_gGrp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:29:20.540408+00:00
-- url     : https://prove2.me/theorems/7d6cb707-5758-55c7-b93f-e62ca3fbb3c2
-- title:
--   Sq: mem g Grp
-- statement:
--   The Sq construction uses the mem g Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L134-L135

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

theorem Formalism.L2.PairingIndexBounds.Eq.Sq.mem_gGrp {Λ₁ Λ₂ Λ₃ A' : AddSubgroup V} {p : V} :
    p ∈ gGrp Λ₁ Λ₂ Λ₃ A' ↔ p ∈ Λ₃ ∧ p ∈ A' ∧ ∃ r, r ∈ Λ₂ ∧ r ∈ A' ∧ p + r ∈ Λ₁ := by sorry
