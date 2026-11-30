-- Prove2me | Theorems.hex_c2.hex_a8.Thm_GlobalTheory_T_period_vector_moebius_transform
-- name    : GlobalTheory.T.period_vector_moebius_transform
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:33:16.977647+00:00
-- url     : https://prove2.me/theorems/c2a83153-f0bb-5764-b06d-12e1078dce33
-- title:
--   T: period vector moebius transform
-- statement:
--   The T construction uses the period vector moebius transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodVectorMoebiusTransformStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodVectorMoebiusTransformStatement.lean#L8-L9

import Mathlib
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.period_vector_moebius_transform : ∀ {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ) (x : Fl g), IsUnit (den γ T) → per T x ᵥ* (den γ T)⁻¹ = per (moeb γ T) (x ᵥ* (γ⁻¹).mat) := by sorry
