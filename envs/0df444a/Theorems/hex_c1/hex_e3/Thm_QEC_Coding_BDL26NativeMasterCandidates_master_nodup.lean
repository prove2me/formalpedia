-- Prove2me | Theorems.hex_c1.hex_e3.Thm_QEC_Coding_BDL26NativeMasterCandidates_master_nodup
-- name    : QEC.Coding.BDL26NativeMasterCandidates.master_nodup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T09:04:25.614223+00:00
-- url     : https://prove2.me/theorems/c1e3baca-78f2-493b-8f0b-6c9ce2a164bf
-- title:
--   BDL26 Native Master Candidates: master nodup
-- statement:
--   The BDL26 Native Master Candidates construction uses the master nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeMasterCandidates.lean#L625-L634
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeMasterCandidates.lean#L625-L634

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
noncomputable section
open scoped Classical

theorem QEC.Coding.BDL26NativeMasterCandidates.master_nodup (S : OddScale) (n : ℕ) :
    (Rows S n).Nodup ∧ ((Rows S n).map Prod.fst).Nodup := by sorry
