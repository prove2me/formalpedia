-- Prove2me | Theorems.hex_84.hex_1b.Thm_P2M_GlobalTheory_RatWeilUnip_invOf_two_eq__b66cf18dac4b
-- name    : P2M_GlobalTheory_RatWeilUnip_invOf_two_eq__b66cf18dac4b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:56:35.543494+00:00
-- url     : https://prove2.me/theorems/841be4d6-03f6-5600-b791-4ad2be47903c
-- title:
--   P2 M Global Theory Rat Weil Unip inv Of two eq  b66cf18dac4b: P2 M Global Theory Rat Weil Unip inv Of two eq  b66cf18dac4b
-- statement:
--   The P2 M Global Theory Rat Weil Unip inv Of two eq  b66cf18dac4b construction uses the P2 M Global Theory Rat Weil Unip inv Of two eq  b66cf18dac4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerUnipotentHasRationalWeilOperatorQuadraticCh.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerUnipotentHasRationalWeilOperatorQuadraticCh.lean#L121-L123

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocalStatement
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticCh
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6f.hex_7c.Thm_GlobalTheory_AdelicSvNQuad_archMul_temperate
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_AdelicSvNQuad_continuous_quad
import Theorems.hex_ff.hex_d9.Thm_GlobalTheory_AdelicSvNQuad_map_quad
import Theorems.hex_b0.hex_bf.Thm_GlobalTheory_AdelicSvNQuad_quad_add
import Theorems.hex_b6.hex_11.Thm_GlobalTheory_AdelicSvNQuad_quad_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open GlobalTheory GlobalTheory.RatWeilUnip
open GlobalTheory.AdelicSvNQuad (quad map_quad quad_neg quad_add continuous_quad archMul archMul_temperate)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_RatWeilUnip_invOf_two_eq__b66cf18dac4b (R : Type) [CommRing R] [Algebra F R] [Invertible (2 : R)] : ⅟(2 : R) = algebraMap F R (2⁻¹) := by sorry

alias «GlobalTheory».«RatWeilUnip».«invOf_two_eq'» := P2M_GlobalTheory_RatWeilUnip_invOf_two_eq__b66cf18dac4b
