-- Prove2me | Theorems.hex_56.hex_33.Thm_P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519
-- name    : P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:57:09.672119+00:00
-- url     : https://prove2.me/theorems/56330874-9686-5092-a3c1-bae3a2f47e8c
-- title:
--   P2 M Global Theory Torsion Integral norm sub le max  e2b2ab2c4519: P2 M Global Theory Torsion Integral norm sub le max  e2b2ab2c4519
-- statement:
--   The P2 M Global Theory Torsion Integral norm sub le max  e2b2ab2c4519 construction uses the P2 M Global Theory Torsion Integral norm sub le max  e2b2ab2c4519 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormXLeOneOfNsmulEqZero.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormXLeOneOfNsmulEqZero.lean#L10-L12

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

theorem P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519 (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by sorry

alias «GlobalTheory».«TorsionIntegral».«norm_sub_le_max'» := P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519
