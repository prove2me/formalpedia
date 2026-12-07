-- Prove2me | Theorems.hex_7e.hex_0b.Thm_GlobalTheory_UnrTate_completion_norms_lt_of_le_exp_log_sub_one
-- name    : GlobalTheory.UnrTate.completion_norms.lt_of_le_exp_log_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:38.80124+00:00
-- url     : https://prove2.me/theorems/7e0bc617-ac8d-5a9f-ad8f-049583fdf32c
-- title:
--   completion norms: lt of le exp log sub one
-- statement:
--   The completion norms construction uses the lt of le exp log sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpow.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpow.lean#L95-L99

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate GlobalTheory.UnrTate.completion_norms

theorem GlobalTheory.UnrTate.completion_norms.lt_of_le_exp_log_sub_one {t s : WithZero (Multiplicative ℤ)} (ht : t ≠ 0)
    (hs : s ≤ WithZero.exp (WithZero.log t - 1)) : s < t := by sorry
