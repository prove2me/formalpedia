-- Prove2me | Theorems.hex_5d.hex_6c.Thm_Formalism_MainNotions_PlaneGram_br_le_vBB_smul
-- name    : Formalism.MainNotions.PlaneGram.br_le_vBB_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:19.444394+00:00
-- url     : https://prove2.me/theorems/5d6c649d-8934-59da-bd5b-19d1e48325ed
-- title:
--   Plane Gram: br le v BB smul
-- statement:
--   The Plane Gram construction uses the br le v BB smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L195-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L195-L211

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

theorem Formalism.MainNotions.PlaneGram.br_le_vBB_smul {σ : Type} (c : K) (n : ℚ) (hc : v c = ((n : ℚ) : WithTop ℚ)) (t : ℝ)
    (F : MvPolynomial σ K) (h : ((t : ℝ) : WithTop ℝ) ≤ vBB v F) :
    (((t + n : ℝ)) : WithTop ℝ) ≤ vBB v (c • F) := by sorry
