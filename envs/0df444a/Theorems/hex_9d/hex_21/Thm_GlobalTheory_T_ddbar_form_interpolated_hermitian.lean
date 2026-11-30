-- Prove2me | Theorems.hex_9d.hex_21.Thm_GlobalTheory_T_ddbar_form_interpolated_hermitian
-- name    : GlobalTheory.T.ddbar_form_interpolated_hermitian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:40.837208+00:00
-- url     : https://prove2.me/theorems/9d212219-20cb-4d29-8181-5c2019553aa1
-- title:
--   T: ddbar form interpolated hermitian
-- statement:
--   The T construction uses the ddbar form interpolated hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitianStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitianStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ddbar_form_interpolated_hermitian : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ} {z : ι → ℂ}, MContDiffAt 2 H₀ z → MContDiffAt 2 H z → ContDiffAt ℝ 2 s z → (∀ᶠ x in 𝓝 z, (H₀ x).IsHermitian) → (∀ᶠ x in 𝓝 z, (H x).IsHermitian) → IsUnit (H₀ z).det → IsUnit (H z).det → ∀ (ξ : ι → ℂ) (v : n → ℂ), GlobalTheory.ddbar (fun x => form (interp H₀ H s x) v v) z ξ ξ = ((1 - s z : ℝ) : ℂ) * GlobalTheory.ddbar (fun x => form (H₀ x) v v) z ξ ξ + (s z : ℂ) * GlobalTheory.ddbar (fun x => form (H x) v v) z ξ ξ + (form (H z) v v - form (H₀ z) v v) * GlobalTheory.leviForm s z ξ ξ + GlobalTheory.del (fun x => (s x : ℂ)) z ξ * (form (H z) v (conn H z ξ *ᵥ v) - form (H₀ z) v (conn H₀ z ξ *ᵥ v)) + starRingEnd ℂ (GlobalTheory.del (fun x => (s x : ℂ)) z ξ) * (form (H z) (conn H z ξ *ᵥ v) v - form (H₀ z) (conn H₀ z ξ *ᵥ v) v) := by sorry
