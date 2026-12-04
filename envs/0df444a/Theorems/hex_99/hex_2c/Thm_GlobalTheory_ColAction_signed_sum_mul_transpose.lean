-- Prove2me | Theorems.hex_99.hex_2c.Thm_GlobalTheory_ColAction_signed_sum_mul_transpose
-- name    : GlobalTheory.ColAction.signed_sum_mul_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:06:19.77532+00:00
-- url     : https://prove2.me/theorems/992c79aa-6dcb-536e-ad7c-d0842c2798e6
-- title:
--   Col Action: signed sum mul transpose
-- statement:
--   The Col Action construction uses the signed sum mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSymplecticHomOfIndefiniteUnitary.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSymplecticHomOfIndefiniteUnitary.lean#L37-L51

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_63.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSymplecticHomOfIndefiniteUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
open GlobalTheory GlobalTheory.ColAction

theorem GlobalTheory.ColAction.signed_sum_mul_transpose {P Q R S : ℕ} (X Y : Matrix (Ix P Q) (Ix R S) ℂ) (k : Mat R S)
    (hk : kᴴ * Jm R S * k = Jm R S) :
    ∑ a, ∑ b, lineSign a b * (X * kᵀ) a b * star ((Y * kᵀ) a b) = ∑ a, ∑ b, lineSign a b * X a b * star (Y a b) := by sorry
