-- Prove2me | Theorems.hex_7f.hex_e0.Thm_GlobalTheory_CyclicVector_exists_linearIndependent_iterates_of_linearIndependent_pow
-- name    : GlobalTheory.CyclicVector.exists_linearIndependent_iterates_of_linearIndependent_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:53:46.434575+00:00
-- url     : https://prove2.me/theorems/7fe07576-5f23-544e-b084-80fc9eae2f7c
-- title:
--   Cyclic Vector: exists linear Independent iterates of linear Independent pow
-- statement:
--   The Cyclic Vector construction uses the exists linear Independent iterates of linear Independent pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearIndependentIteratesOfLinearIndepende.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearIndependentIteratesOfLinearIndepende.lean#L7-L41

import Mathlib
import Definitions.hex_14.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearIndependentIteratesOfLinearIndepende
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Polynomial
open GlobalTheory GlobalTheory.CyclicVector

theorem GlobalTheory.CyclicVector.exists_linearIndependent_iterates_of_linearIndependent_pow {K : Type} [Field K] {r : ℕ}
    (g : Matrix (Fin r) (Fin r) K)
    (hg : LinearIndependent K (fun i : Fin r => g ^ (i : ℕ))) :
    ∃ v : Fin r → K, LinearIndependent K (fun i : Fin r => (g ^ (i : ℕ)) *ᵥ v) := by sorry
