-- Prove2me | Theorems.hex_5c.hex_82.Thm_UpperTheory_V_Fb_exists_re_im
-- name    : UpperTheory.V.Fb.exists_re_im
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:00:59.202581+00:00
-- url     : https://prove2.me/theorems/5c828440-d40b-5d9f-b0b2-15a6c88b6a42
-- title:
--   Fb: exists re im
-- statement:
--   The Fb construction uses the exists re im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/MultiCentre.lean#L76-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/MultiCentre.lean#L76-L101

import Definitions.hex_b5.hex_14.Def_Development_AutomorphicArithmetic_DivisorFrames_MemAdjoinGelfandSupOfCommuteGlGenerators
import Definitions.hex_a9.hex_92.Def_Development_AutomorphicArithmetic_DivisorFrames_GelfandElementMemAdjoinCapelliCoeffs
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable {A ι : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem UpperTheory.V.Fb.exists_re_im {B : Type} [Ring B] [Algebra ℝ B] (w : ℂ ⊗[ℝ] B) (hw : ∀ x : B, (1 ⊗ₜ x) * w = w * (1 ⊗ₜ x)) :
    ∃ p ∈ Subalgebra.center ℝ B, ∃ q ∈ Subalgebra.center ℝ B, w = (1 : ℂ) ⊗ₜ p + Complex.I ⊗ₜ q := by sorry
