-- Prove2me | Theorems.hex_ab.hex_b3.Thm_GlobalTheory_T_isAlgebraicHeckeCharOfWeight_of_integer_expo
-- name    : GlobalTheory.T.isAlgebraicHeckeCharOfWeight_of_integer_expo
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:32:45.740474+00:00
-- url     : https://prove2.me/theorems/abb3aabb-c348-5cc3-baf2-83ec8dbc6b44
-- title:
--   T: is Algebraic Hecke Char Of Weight of integer expo
-- statement:
--   The T construction uses the is Algebraic Hecke Char Of Weight of integer expo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfWeightOfIntegerExpoStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfWeightOfIntegerExpoStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAlgebraicHeckeCharOfWeight_of_integer_expo : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (χ : HChar E) (n : (E →+* ℂ) → ℤ), (∀ τ, expo χ τ = n τ) → IsAlgPos χ n := by sorry
