-- Prove2me | Theorems.hex_7d.hex_40.Thm_UpperTheory_V_CongNum_pow_val_mul
-- name    : UpperTheory.V.CongNum.pow_val_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:53.194501+00:00
-- url     : https://prove2.me/theorems/7d404f16-47f1-5848-b1bd-2036aeb55eef
-- title:
--   Cong Num: pow val mul
-- statement:
--   The Cong Num construction uses the pow val mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L58-L59

import Mathlib
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_99.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CongNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.CongNum

theorem UpperTheory.V.CongNum.pow_val_mul {k : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1) (a b : ZMod k) : z ^ (a * b).val = (z ^ a.val) ^ b.val := by sorry
