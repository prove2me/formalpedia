-- Prove2me | Theorems.hex_c7.hex_32.Thm_GlobalTheory_T_om_quotient_twist_det
-- name    : GlobalTheory.T.om_quotient_twist_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:42.324711+00:00
-- url     : https://prove2.me/theorems/c732328f-a00f-5213-86b4-9084510a4eb5
-- title:
--   T: om quotient twist det
-- statement:
--   The T construction uses the om quotient twist det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmQuotientTwistDetStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmQuotientTwistDetStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDet
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_3e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.om_quotient_twist_det : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r n : ℕ) (μ : kˣ →* ℂˣ) (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (τ : Representation ℂ (GL (Fin n) k) W), OmQuot μ σ τ ↔ OmQuot 1 (twist σ (detChar (Fin r) μ⁻¹)) (twist τ (detChar (Fin n) μ)) := by sorry
