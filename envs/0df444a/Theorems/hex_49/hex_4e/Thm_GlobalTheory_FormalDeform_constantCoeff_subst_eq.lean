-- Prove2me | Theorems.hex_49.hex_4e.Thm_GlobalTheory_FormalDeform_constantCoeff_subst_eq
-- name    : GlobalTheory.FormalDeform.constantCoeff_subst_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:48.272429+00:00
-- url     : https://prove2.me/theorems/494eb738-e28a-5ca2-a906-93ce16829d12
-- title:
--   Formal Deform: constant Coeff subst eq
-- statement:
--   The Formal Deform construction uses the constant Coeff subst eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFormalDeformationPowerSeriesSolution.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFormalDeformationPowerSeriesSolution.lean#L10-L18

import Mathlib
import Definitions.hex_4a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbeddingStatement
import Definitions.hex_98.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeformMultipleZerosLinearFamilyStatement
import Definitions.hex_ef.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterateDerivativeFunMulSubstLeibnizStatement
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormalDeformationPowerSeriesSolution
import Theorems.hex_39.hex_35.Thm_GlobalTheory_TaylorSubst_constantCoeff_subst_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FormalDeform

theorem GlobalTheory.FormalDeform.constantCoeff_subst_eq {k : Type} [Field k] (a φ : PowerSeries k)
    (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (φ.subst a : PowerSeries k) = PowerSeries.constantCoeff φ := by sorry
