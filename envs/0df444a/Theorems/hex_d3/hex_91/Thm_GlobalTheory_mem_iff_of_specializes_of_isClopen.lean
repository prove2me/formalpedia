-- Prove2me | Theorems.hex_d3.hex_91.Thm_GlobalTheory_mem_iff_of_specializes_of_isClopen
-- name    : GlobalTheory.mem_iff_of_specializes_of_isClopen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T22:38:44.445202+00:00
-- url     : https://prove2.me/theorems/d391d87b-8451-5ca9-8865-9052761a427f
-- title:
--   Global Theory: mem iff of specializes of is Clopen
-- statement:
--   The Global Theory construction uses the mem iff of specializes of is Clopen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLocallyConstantComapAlgClosureTensorOfH.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLocallyConstantComapAlgClosureTensorOfH.lean#L17-L19

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_34.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLocallyConstantComapAlgClosureTensorOfH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory
open IsLocalRing

theorem GlobalTheory.mem_iff_of_specializes_of_isClopen {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (hV : IsClopen V) {y y' : Y} (h : y ⤳ y') : y ∈ V ↔ y' ∈ V := by sorry
