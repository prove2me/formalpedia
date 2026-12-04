-- Prove2me | Theorems.hex_a6.hex_15.Thm_UpperTheory_V_CongNum_norm_le_prod
-- name    : UpperTheory.V.CongNum.norm_le_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:19:07.270893+00:00
-- url     : https://prove2.me/theorems/a615903c-e656-5896-9794-4b4d229d092f
-- title:
--   Cong Num: norm le prod
-- statement:
--   The Cong Num construction uses the norm le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CongNum.lean#L44-L51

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

theorem UpperTheory.V.CongNum.norm_le_prod {l : ℕ} [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ) {S : Type} [Fintype S] (f : S → ℂ)
    (hi : ∀ s, IsIntegral ℤ (f s)) (n : ℤ) (hn : (n : ℂ) = ∏ s, f s) {T : Type} [Fintype T] (j : T → S)
    (hj : Function.Injective j) : ‖(n : PadicAlgCl l)‖ ≤ ∏ t, ‖ι.symm (f (j t))‖ := by sorry
