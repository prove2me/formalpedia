-- Prove2me | Theorems.hex_94.hex_05.Thm_P2M_GlobalTheory_ThetaQuasiRatF_symp_eq_symplOF__fdfbba41f479
-- name    : P2M_GlobalTheory_ThetaQuasiRatF_symp_eq_symplOF__fdfbba41f479
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:49.228943+00:00
-- url     : https://prove2.me/theorems/94059128-254e-523f-b353-b7a8cbfc8dbd
-- title:
--   P2 M Global Theory Theta Quasi Rat F symp eq sympl OF  fdfbba41f479: P2 M Global Theory Theta Quasi Rat F symp eq sympl OF  fdfbba41f479
-- statement:
--   The P2 M Global Theory Theta Quasi Rat F symp eq sympl OF  fdfbba41f479 construction uses the P2 M Global Theory Theta Quasi Rat F symp eq sympl OF  fdfbba41f479 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformRationalTranslateQuasiInvariantCm.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformRationalTranslateQuasiInvariantCm.lean#L29-L52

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

theorem P2M_GlobalTheory_ThetaQuasiRatF_symp_eq_symplOF__fdfbba41f479 (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E)
    (JT : Matrix (Fin nT) (Fin nT) E) (ξ₀ : E) (JA : Matrix (Fin nT) (Fin nT) E) (JB : Matrix (Fin nS) (Fin nS) E)
    (ξ : AF F ⊗[F] E) (hA : JA = JTᵀ) (hB : ξ • incM F JB = incM F (ξ₀ • JS⁻¹)) (x y : WOF F E nS nT) :
    symp (cA σ) ξ (incM F JA) (incM F JB) x y = symplOF σ JS JT ξ₀ x y := by sorry

alias «GlobalTheory».«ThetaQuasiRatF».«symp_eq_symplOF'» := P2M_GlobalTheory_ThetaQuasiRatF_symp_eq_symplOF__fdfbba41f479
