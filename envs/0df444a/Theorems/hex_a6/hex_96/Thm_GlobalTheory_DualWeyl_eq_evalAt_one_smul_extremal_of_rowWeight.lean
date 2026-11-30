-- Prove2me | Theorems.hex_a6.hex_96.Thm_GlobalTheory_DualWeyl_eq_evalAt_one_smul_extremal_of_rowWeight
-- name    : GlobalTheory.DualWeyl.eq_evalAt_one_smul_extremal_of_rowWeight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:48:22.039177+00:00
-- url     : https://prove2.me/theorems/a6969195-475c-4d73-89d5-caf78fdfe878
-- title:
--   Dual Weyl: eq eval At one smul extremal of row Weight
-- statement:
--   The Dual Weyl construction uses the eq eval At one smul extremal of row Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylEqEvalAtOneSmulExtremalOfRowWeight.lean#L34-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylEqEvalAtOneSmulExtremalOfRowWeight.lean#L34-L60

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.DualWeyl

theorem GlobalTheory.DualWeyl.eq_evalAt_one_smul_extremal_of_rowWeight (K : Type) [Field K] [Infinite K] (N : ℕ) (la : Fin N → ℕ)
    (hla : Antitone la) (f : Pol N K) (hf : f ∈ nabla la K)
    (hw' : IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW N N) f la) : f = evalAt 1 f • extremal la K := by sorry
