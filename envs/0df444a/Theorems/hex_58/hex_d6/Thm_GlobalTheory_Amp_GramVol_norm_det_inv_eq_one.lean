-- Prove2me | Theorems.hex_58.hex_d6.Thm_GlobalTheory_Amp_GramVol_norm_det_inv_eq_one
-- name    : GlobalTheory.Amp.GramVol.norm_det_inv_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:34.114478+00:00
-- url     : https://prove2.me/theorems/58d6454f-4b1e-544f-a387-d48d6fae4283
-- title:
--   Gram Vol: norm det inv eq one
-- statement:
--   The Gram Vol construction uses the norm det inv eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulVec.lean#L164-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulVec.lean#L164-L180

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_3e.hex_36.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MeasurePreservingPiCompProd
import Definitions.hex_43.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.GramVol

theorem GlobalTheory.Amp.GramVol.norm_det_inv_eq_one {k : ℕ} {m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hm : m ∈ UH (Hb k)) :
    ‖(m⁻¹).det‖ = 1 := by sorry
