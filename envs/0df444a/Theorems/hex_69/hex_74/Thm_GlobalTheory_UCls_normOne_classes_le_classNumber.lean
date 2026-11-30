-- Prove2me | Theorems.hex_69.hex_74.Thm_GlobalTheory_UCls_normOne_classes_le_classNumber
-- name    : GlobalTheory.UCls.normOne_classes_le_classNumber
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:11:36.680804+00:00
-- url     : https://prove2.me/theorems/69740e66-5a01-5c32-a878-1eda088b1cd9
-- title:
--   UCls: norm One classes le class Number
-- statement:
--   The UCls construction uses the norm One classes le class Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L248-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L248-L264

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct

theorem GlobalTheory.UCls.normOne_classes_le_classNumber : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∃ S : Finset (RA (maximalRealSubfield E) E), S.card ≤ classNumber E ∧ ∀ t : RA (maximalRealSubfield E) E, IsTA (IsCMField.complexConj E) t → ∃ s ∈ S, ∃ u : E, u * cc u = 1 ∧ ∃ k : RA (maximalRealSubfield E) E, IsTA (IsCMField.complexConj E) k ∧ k ∈ hat1 (maximalRealSubfield E) {x : E | IsIntegral ℤ x} ∧ IsTA (IsCMField.complexConj E) s ∧ t = ((1 : IsDedekindDomain.FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ⊗ₜ u) * s * k := by sorry
