-- Prove2me | Theorems.hex_59.hex_5e.Thm_GlobalTheory_AdelicFactorial_exists_nat_mem_of_isOpen
-- name    : GlobalTheory.AdelicFactorial.exists_nat_mem_of_isOpen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:04.141073+00:00
-- url     : https://prove2.me/theorems/595e71ca-1df2-50d5-aef6-48c5e1c80d62
-- title:
--   Adelic Factorial: exists nat mem of is Open
-- statement:
--   The Adelic Factorial construction uses the exists nat mem of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPosNatMemOpenAdeleSubgroup.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPosNatMemOpenAdeleSubgroup.lean#L43-L49

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.AdelicFactorial

theorem GlobalTheory.AdelicFactorial.exists_nat_mem_of_isOpen : ∀ (F : Type) [Field F] [NumberField F] (U : AddSubgroup (AF F)),
    IsOpen (U : Set (AF F)) → ∃ N : ℕ, 0 < N ∧ pairA F 0 (N : Af F) ∈ U := by sorry
