-- Prove2me | Theorems.hex_a7.hex_d3.Thm_QEC_Coding_BDL26NativeMasterCandidates_master_accounting
-- name    : QEC.Coding.BDL26NativeMasterCandidates.master_accounting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T09:09:47.880824+00:00
-- url     : https://prove2.me/theorems/a7d3b75c-9683-48a6-a68c-1a24567d0175
-- title:
--   BDL26 Native Master Candidates: master accounting
-- statement:
--   The BDL26 Native Master Candidates construction uses the master accounting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeMasterCandidates.lean#L430-L434
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeMasterCandidates.lean#L430-L434

import Definitions.hex_11.hex_92.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeSupportMetadata
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
import Mathlib.Data.List.Sublists
import Definitions.hex_5e.hex_61.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeMasterCandidates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeMasterCandidates
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling

theorem QEC.Coding.BDL26NativeMasterCandidates.master_accounting (S : OddScale) (n : ℕ) :
    (masterCandidatesQ S n).operations=(BDL26NativePresentationGenerator.setupQ S n).2+
      (quadruplesQ (candidateQ S n) (actualCodes S n)).operations+2 ∧
      (masterCandidatesQ S n).allocations=BDL26NativePresentationGenerator.allocatedRecords S n+
        (quadruplesQ (candidateQ S n) (actualCodes S n)).allocations+1 := by sorry
