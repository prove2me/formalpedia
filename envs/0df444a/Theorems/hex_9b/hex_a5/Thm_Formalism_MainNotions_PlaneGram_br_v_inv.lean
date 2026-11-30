-- Prove2me | Theorems.hex_9b.hex_a5.Thm_Formalism_MainNotions_PlaneGram_br_v_inv
-- name    : Formalism.MainNotions.PlaneGram.br_v_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:33:00.017573+00:00
-- url     : https://prove2.me/theorems/9ba56f60-64a1-59f6-8ddd-a942c8dd67fc
-- title:
--   Plane Gram: br v inv
-- statement:
--   The Plane Gram construction uses the br v inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L213-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L213-L215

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

theorem Formalism.MainNotions.PlaneGram.br_v_inv (c : K) (n : ℚ) (hc : v c = ((n : ℚ) : WithTop ℚ)) : v c⁻¹ = (((-n : ℚ)) : WithTop ℚ) := by sorry
