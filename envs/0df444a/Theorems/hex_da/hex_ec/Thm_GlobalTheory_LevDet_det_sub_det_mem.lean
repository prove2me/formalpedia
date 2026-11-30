-- Prove2me | Theorems.hex_da.hex_ec.Thm_GlobalTheory_LevDet_det_sub_det_mem
-- name    : GlobalTheory.LevDet.det_sub_det_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:29:15.967512+00:00
-- url     : https://prove2.me/theorems/daecc06c-b232-5b9b-bf52-9800c3b166e7
-- title:
--   Lev Det: det sub det mem
-- statement:
--   The Lev Det construction uses the det sub det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelGroupLatticeCongruence.lean#L66-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelGroupLatticeCongruence.lean#L66-L84

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.LevDet

theorem GlobalTheory.LevDet.det_sub_det_mem {K : Type} [CommRing K] (S J : AddSubgroup K) (h1 : (1 : K) ∈ S)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hJ : ∀ x ∈ S, ∀ y ∈ J, x * y ∈ J) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S)
    (h : ∀ i j, A i j - B i j ∈ J) : A.det - B.det ∈ J := by sorry
