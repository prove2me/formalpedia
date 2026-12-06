-- Prove2me | Theorems.hex_bd.hex_e7.Thm_P2M_GlobalTheory_ThetaQuasiRatF_cA_eq_cAF__1d0e69f439d5
-- name    : P2M_GlobalTheory_ThetaQuasiRatF_cA_eq_cAF__1d0e69f439d5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:53.87373+00:00
-- url     : https://prove2.me/theorems/bde7375a-4053-53f3-9f3a-2cc90fd695c2
-- title:
--   P2 M Global Theory Theta Quasi Rat F c A eq c AF  1d0e69f439d5: P2 M Global Theory Theta Quasi Rat F c A eq c AF  1d0e69f439d5
-- statement:
--   The P2 M Global Theory Theta Quasi Rat F c A eq c AF  1d0e69f439d5 construction uses the P2 M Global Theory Theta Quasi Rat F c A eq c AF  1d0e69f439d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformRationalTranslateQuasiInvariantCm.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformRationalTranslateQuasiInvariantCm.lean#L17-L21

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransformStatement
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_5f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariantCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.ThetaQuasiRatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThetaQuasiRatF_cA_eq_cAF__1d0e69f439d5 (σ : E →ₐ[F] E) (z : AF F ⊗[F] E) : cA σ z = cAF σ z := by sorry

alias «GlobalTheory».«ThetaQuasiRatF».«cA_eq_cAF'» := P2M_GlobalTheory_ThetaQuasiRatF_cA_eq_cAF__1d0e69f439d5
