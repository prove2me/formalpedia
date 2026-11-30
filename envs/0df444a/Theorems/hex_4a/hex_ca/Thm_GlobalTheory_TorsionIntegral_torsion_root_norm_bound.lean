-- Prove2me | Theorems.hex_4a.hex_ca.Thm_GlobalTheory_TorsionIntegral_torsion_root_norm_bound
-- name    : GlobalTheory.TorsionIntegral.torsion_root_norm_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:20:30.716948+00:00
-- url     : https://prove2.me/theorems/4aca9693-f9ae-574c-9222-a7508698025d
-- title:
--   Torsion Integral: torsion root norm bound
-- statement:
--   The Torsion Integral construction uses the torsion root norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormXLeOneOfNsmulEqZero.lean#L37-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormXLeOneOfNsmulEqZero.lean#L37-L79

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionIntegral
open IsUltrametricDist WeierstrassCurve
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.TorsionIntegral.torsion_root_norm_bound {A B x₁ x₂ x₃ l n : K} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (e1 : x₁ + x₂ + x₃ = l ^ 2) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = A - 2 * l * n)
    (e3 : x₁ * x₂ * x₃ = n ^ 2 - B) (h12 : ‖x₂‖ ≤ ‖x₁‖) (h2 : 1 < ‖x₂‖) : ‖x₂‖ ≤ ‖x₃‖ := by sorry
