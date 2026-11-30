-- Prove2me | Theorems.hex_93.hex_31.Thm_GlobalTheory_Cong_polyApprox_zero_padic
-- name    : GlobalTheory.Cong.polyApprox_zero_padic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:52:29.577452+00:00
-- url     : https://prove2.me/theorems/933113f9-aa23-5935-bca1-9b9902326932
-- title:
--   Cong: poly Approx zero padic
-- statement:
--   The Cong construction uses the poly Approx zero padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolyApproxZeroPadic.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolyApproxZeroPadic.lean#L58-L75

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormAevalSubLe
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cong
variable {k : Type} [NormedField k]
variable [NormOneClass k] [IsUltrametricDist k]

theorem GlobalTheory.Cong.polyApprox_zero_padic (p : ℕ) [Fact p.Prime] :
    PolyApprox (fun _ : Unit => (0 : ℚ_[p])) {θ | ∃ n : ℕ, θ = fun _ => (p : ℚ_[p]) ^ (n + 1)} ∧
      (fun _ : Unit => (0 : ℚ_[p])) ∉ {θ : Unit → ℚ_[p] | ∃ n : ℕ, θ = fun _ => (p : ℚ_[p]) ^ (n + 1)} := by sorry
