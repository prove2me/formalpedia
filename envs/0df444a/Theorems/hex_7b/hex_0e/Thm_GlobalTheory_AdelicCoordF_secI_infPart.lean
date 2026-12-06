-- Prove2me | Theorems.hex_7b.hex_0e.Thm_GlobalTheory_AdelicCoordF_secI_infPart
-- name    : GlobalTheory.AdelicCoordF.secI_infPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:36.805561+00:00
-- url     : https://prove2.me/theorems/7b0e95d3-3771-5061-bfb9-6aa5d27879e8
-- title:
--   Adelic Coord F: sec I inf Part
-- statement:
--   The Adelic Coord F construction uses the sec I inf Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLinearCoordinatesContinuousFiniteRealPoint.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLinearCoordinatesContinuousFiniteRealPoint.lean#L30-L37

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepParts
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousFiniteRealPoint
import Theorems.hex_e9.hex_2a.Thm_GlobalTheory_AdelicCoord_incF_sndA
import Theorems.hex_c3.hex_2e.Thm_GlobalTheory_AdelicCoord_incI_fstA
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_AdelicCoord_pairA_mul_eq_zero_iff_fst
import Theorems.hex_c4.hex_77.Thm_GlobalTheory_AdelicCoord_pairA_mul_eq_zero_iff_snd
import Theorems.hex_92.hex_f5.Thm_GlobalTheory_AdelicCoord_secI_infPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.AdelicCoordF
open GlobalTheory.AdelicCoord (incF incI incF_sndA incI_fstA pairA_mul_eq_zero_iff_snd pairA_mul_eq_zero_iff_fst)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdelicCoordF.secI_infPart (z : AF F ⊗[F] E) :
    secI F E (Formalism.IndefR.DatumF.infPartF F E z) = pairA F 1 0 • z := by sorry
