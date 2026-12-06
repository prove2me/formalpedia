-- Prove2me | Theorems.hex_c2.hex_74.Thm_UpperTheory_V_Fb_multiCentre
-- name    : UpperTheory.V.Fb.multiCentre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:02:07.80777+00:00
-- url     : https://prove2.me/theorems/c2740bad-a15e-5efd-bdb3-c8ceda4dd077
-- title:
--   Fb: multi Centre
-- statement:
--   The Fb construction uses the multi Centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/MultiCentre.lean#L21-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/MultiCentre.lean#L21-L62

import Definitions.hex_b5.hex_14.Def_Development_AutomorphicArithmetic_DivisorFrames_MemAdjoinGelfandSupOfCommuteGlGenerators
import Definitions.hex_a9.hex_92.Def_Development_AutomorphicArithmetic_DivisorFrames_GelfandElementMemAdjoinCapelliCoeffs
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem UpperTheory.V.Fb.multiCentre [Fintype ι] (X : ι → Fin n → Fin n → A) (hX : ∀ i, GlRel (X i))
    (hc : ∀ i j, i ≠ j → ∀ a b c d, Commute (X i a b) (X j c d)) {z : A}
    (hz : z ∈ Algebra.adjoin ℂ {x | ∃ i a b, x = X i a b}) (hzc : ∀ i a b, X i a b * z = z * X i a b) :
    z ∈ Algebra.adjoin ℂ {x | ∃ i u, x = qdet (X i) u} := by sorry
