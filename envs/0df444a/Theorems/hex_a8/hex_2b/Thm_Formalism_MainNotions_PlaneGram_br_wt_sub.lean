-- Prove2me | Theorems.hex_a8.hex_2b.Thm_Formalism_MainNotions_PlaneGram_br_wt_sub
-- name    : Formalism.MainNotions.PlaneGram.br_wt_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:28.67155+00:00
-- url     : https://prove2.me/theorems/a82b1a31-2da8-53a5-b333-b40f0df42c74
-- title:
--   Plane Gram: br wt sub
-- statement:
--   The Plane Gram construction uses the br wt sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L23-L26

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.PlaneGram.br_wt_sub (a b : WithTop ℤ) (n : ℤ) (h : a ≤ b + ((n : ℤ) : WithTop ℤ)) :
    a + ((-n : ℤ) : WithTop ℤ) ≤ b := by sorry
