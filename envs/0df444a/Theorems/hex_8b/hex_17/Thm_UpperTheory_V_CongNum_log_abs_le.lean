-- Prove2me | Theorems.hex_8b.hex_17.Thm_UpperTheory_V_CongNum_log_abs_le
-- name    : UpperTheory.V.CongNum.log_abs_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:49.42497+00:00
-- url     : https://prove2.me/theorems/8b17dd6e-2e56-5ec1-ae7e-a1635a0f34e1
-- title:
--   Cong Num: log abs le
-- statement:
--   The Cong Num construction uses the log abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L24-L34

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

theorem UpperTheory.V.CongNum.log_abs_le {S : Type} [Fintype S] (f : S → ℂ) (n : ℤ) (hn : (n : ℂ) = ∏ s, f s) (h0 : ∀ s, f s ≠ 0)
    (R : ℝ) (hR : ∀ s, ‖f s‖ ≤ R) : n ≠ 0 ∧ Real.log |(n : ℝ)| ≤ Fintype.card S * Real.log R := by sorry
