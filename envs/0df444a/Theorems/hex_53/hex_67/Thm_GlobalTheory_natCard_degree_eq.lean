-- Prove2me | Theorems.hex_53.hex_67.Thm_GlobalTheory_natCard_degree_eq
-- name    : GlobalTheory.natCard_degree_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T11:10:51.274103+00:00
-- url     : https://prove2.me/theorems/53675067-79f6-40ff-82a7-36fce5455003
-- title:
--   Global Theory: nat Card degree eq
-- statement:
--   The Global Theory construction uses the nat Card degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MonomialCountAndBinomialEstimates.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MonomialCountAndBinomialEstimates.lean#L32-L36

import Mathlib
import Definitions.hex_1f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MonomialCountAndBinomialEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset

theorem GlobalTheory.natCard_degree_eq (σ : Type*) [Fintype σ] (a : ℕ) :
    Nat.card {α : σ →₀ ℕ // α.degree = a} = (a + Fintype.card σ - 1).choose a := by sorry
