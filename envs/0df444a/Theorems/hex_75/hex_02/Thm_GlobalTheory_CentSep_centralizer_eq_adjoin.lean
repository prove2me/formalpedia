-- Prove2me | Theorems.hex_75.hex_02.Thm_GlobalTheory_CentSep_centralizer_eq_adjoin
-- name    : GlobalTheory.CentSep.centralizer_eq_adjoin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:22:05.666877+00:00
-- url     : https://prove2.me/theorems/750208b7-f620-40d9-a92f-a48da55b001b
-- title:
--   Cent Sep: centralizer eq adjoin
-- statement:
--   The Cent Sep construction uses the centralizer eq adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyLeBaseChange.lean#L52-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyLeBaseChange.lean#L52-L138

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

theorem GlobalTheory.CentSep.centralizer_eq_adjoin : ∀ (F B : Type) [Field F] [Ring B] [Algebra F B]
    [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B] (n : ℕ),
    Module.finrank F B = n ^ 2 → ∀ g : B, (minpoly F g).Separable →
      (minpoly F g).natDegree = n → Subalgebra.centralizer F {g} = Algebra.adjoin F {g} := by sorry
