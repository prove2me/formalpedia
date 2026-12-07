-- Prove2me | Theorems.hex_59.hex_b5.Thm_P2M_GlobalTheory_DblEvalLaw_row_mul_blkA__mem_725477ef871f
-- name    : P2M_GlobalTheory_DblEvalLaw_row_mul_blkA__mem_725477ef871f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:15.304422+00:00
-- url     : https://prove2.me/theorems/59b59fa7-c761-5480-9914-c2547bce8857
-- title:
--   P2 M Global Theory Dbl Eval Law row mul blk A  mem 725477ef871f: P2 M Global Theory Dbl Eval Law row mul blk A  mem 725477ef871f
-- statement:
--   The P2 M Global Theory Dbl Eval Law row mul blk A  mem 725477ef871f construction uses the P2 M Global Theory Dbl Eval Law row mul blk A  mem 725477ef871f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L152-L155

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.DblEvalLaw
open Matrix
variable {R A : Type} [CommRing R] [Invertible (2 : R)] [CommRing A] [Algebra R A] {c : A →ₐ[R] A}
  {α β m' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype m'] [DecidableEq m']
  (e : m' ⊕ m' ≃ β)

theorem P2M_GlobalTheory_DblEvalLaw_row_mul_blkA__mem_725477ef871f (z : Matrix α β A) (r : α) : (z * (blkA₁ (A := A) e)ᵀ) r ∈ diagSub A e := by sorry

alias «GlobalTheory».«DblEvalLaw».«row_mul_blkA₁_mem» := P2M_GlobalTheory_DblEvalLaw_row_mul_blkA__mem_725477ef871f
