-- Prove2me | Theorems.hex_a7.hex_cb.Thm_GlobalTheory_T_superconnection_base_function_leibniz
-- name    : GlobalTheory.T.superconnection_base_function_leibniz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:47:48.283569+00:00
-- url     : https://prove2.me/theorems/a7cb838e-d9cf-54f3-acbe-c1145b22bb78
-- title:
--   T: superconnection base function leibniz
-- statement:
--   The T construction uses the superconnection base function leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionBaseFunctionLeibnizStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionBaseFunctionLeibnizStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_cf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibnizStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.superconnection_base_function_leibniz : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (ψ : E → ℂ) (r : Pt E g → Ext (n + n + g)) (P : Pt E g), DifferentiableAt ℝ ψ P.1 → DifferentiableAt ℝ r P → superconn τ h β u (fun Q => ψ Q.1 • r Q) P = ψ P.1 • superconn τ h β u r P + dBase β ψ P.1 (r P) := by sorry
