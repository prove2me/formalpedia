-- Prove2me | Theorems.hex_57.hex_13.Thm_GlobalTheory_CentSep_aeval_mem_span_pow
-- name    : GlobalTheory.CentSep.aeval_mem_span_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:42:29.054354+00:00
-- url     : https://prove2.me/theorems/57131c23-5b1b-59f5-8d72-02d902f076d6
-- title:
--   Cent Sep: aeval mem span pow
-- statement:
--   The Cent Sep construction uses the aeval mem span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyLeBaseChange.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyLeBaseChange.lean#L10-L23

import Mathlib
import Definitions.hex_6a.hex_57.Def_GroundTheory_Brauer_Degree
import Definitions.hex_20.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamily
import Definitions.hex_0e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommuteStatement
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial TensorProduct
open GlobalTheory GlobalTheory.CentSep

theorem GlobalTheory.CentSep.aeval_mem_span_pow {K S : Type} [Field K] [Ring S] [Nontrivial S] [Algebra K S] (x : S)
    (hx : IsIntegral K x) (q : K[X]) :
    aeval x q ∈ Submodule.span K (Set.range fun j : Fin (minpoly K x).natDegree => x ^ (j : ℕ)) := by sorry
