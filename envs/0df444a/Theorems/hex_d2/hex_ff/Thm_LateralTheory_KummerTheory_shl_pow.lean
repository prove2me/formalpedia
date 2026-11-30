-- Prove2me | Theorems.hex_d2.hex_ff.Thm_LateralTheory_KummerTheory_shl_pow
-- name    : LateralTheory.KummerTheory.shl_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:35.234136+00:00
-- url     : https://prove2.me/theorems/d2ff4b50-04fe-5879-abfc-87f5e6e5fc69
-- title:
--   Kummer Theory: shl pow
-- statement:
--   The Kummer Theory construction uses the shl pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepLocPf.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepLocPf.lean#L17-L32

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_65.hex_e7.Def_Development_EtaleCohomology_KummerTheory_SHInsepLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory
variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]
variable [IsPurelyInseparable κ K] {A : Type} [CommRing A] [Algebra κ A]

theorem LateralTheory.KummerTheory.shl_pow (q : ℕ) [ExpChar κ q] [ExpChar (A ⊗[κ] K) q] (y : A ⊗[κ] K) :
    ∃ n : ℕ, ∃ a : A, y ^ q ^ n = algebraMap A (A ⊗[κ] K) a := by sorry
