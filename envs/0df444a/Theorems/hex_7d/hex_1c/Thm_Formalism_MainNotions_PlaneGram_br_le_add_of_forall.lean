-- Prove2me | Theorems.hex_7d.hex_1c.Thm_Formalism_MainNotions_PlaneGram_br_le_add_of_forall
-- name    : Formalism.MainNotions.PlaneGram.br_le_add_of_forall
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:18.277527+00:00
-- url     : https://prove2.me/theorems/7d1ca18b-4c02-5538-a402-1424aa10cabb
-- title:
--   Plane Gram: br le add of forall
-- statement:
--   The Plane Gram construction uses the br le add of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L225-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L225-L243

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.PlaneGram.br_le_add_of_forall (y z : WithTop ℝ) (e : ℝ)
    (h : ∀ t : ℝ, ((t : ℝ) : WithTop ℝ) ≤ y → ((t - e : ℝ) : WithTop ℝ) ≤ z) : y ≤ z + ((e : ℝ) : WithTop ℝ) := by sorry
