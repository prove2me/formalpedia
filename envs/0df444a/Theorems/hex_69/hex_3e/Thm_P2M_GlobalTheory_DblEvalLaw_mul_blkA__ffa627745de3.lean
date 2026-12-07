-- Prove2me | Theorems.hex_69.hex_3e.Thm_P2M_GlobalTheory_DblEvalLaw_mul_blkA__ffa627745de3
-- name    : P2M_GlobalTheory_DblEvalLaw_mul_blkA__ffa627745de3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:30.215571+00:00
-- url     : https://prove2.me/theorems/693e15b6-e84f-512d-8a84-54ec8b17d512
-- title:
--   P2 M Global Theory Dbl Eval Law mul blk A  ffa627745de3: P2 M Global Theory Dbl Eval Law mul blk A  ffa627745de3
-- statement:
--   The P2 M Global Theory Dbl Eval Law mul blk A  ffa627745de3 construction uses the P2 M Global Theory Dbl Eval Law mul blk A  ffa627745de3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L124-L132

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
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
  {β m' : Type} [Fintype β] [DecidableEq β] [Fintype m'] [DecidableEq m'] (e : m' ⊕ m' ≃ β)

theorem P2M_GlobalTheory_DblEvalLaw_mul_blkA__ffa627745de3 {P : Matrix β β A} (h : KeepsDiag e P) : P * blkA₁ e = blkA₁ e * blkMat e (leviMat e P) 1 := by sorry

alias «GlobalTheory».«DblEvalLaw».«mul_blkA₁» := P2M_GlobalTheory_DblEvalLaw_mul_blkA__ffa627745de3
