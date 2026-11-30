-- Prove2me | Theorems.hex_c9.hex_80.Thm_GlobalTheory_UnitLemma_Desc_idem_mul_aeval_idem_mul
-- name    : GlobalTheory.UnitLemma.Desc.idem_mul_aeval_idem_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:59:52.937928+00:00
-- url     : https://prove2.me/theorems/c98043d4-b01e-5f11-a88d-c337acf49325
-- title:
--   Desc: idem mul aeval idem mul
-- statement:
--   The Desc construction uses the idem mul aeval idem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIntegralOrIsIntegralInvInFieldFactor.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIntegralOrIsIntegralInvInFieldFactor.lean#L13-L22

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIntegralOrIsIntegralInvInFieldFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial

theorem GlobalTheory.UnitLemma.Desc.idem_mul_aeval_idem_mul {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {f : A}
    (hf : IsIdempotentElem f) (w : A) (p : R[X]) :
    f * aeval (f * w) p = f * aeval w p := by sorry
