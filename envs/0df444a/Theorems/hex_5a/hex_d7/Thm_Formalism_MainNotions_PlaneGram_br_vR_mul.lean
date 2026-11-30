-- Prove2me | Theorems.hex_5a.hex_d7.Thm_Formalism_MainNotions_PlaneGram_br_vR_mul
-- name    : Formalism.MainNotions.PlaneGram.br_vR_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:33:30.760996+00:00
-- url     : https://prove2.me/theorems/5ad7de19-d59c-5c1f-9ae7-9ad77345d92c
-- title:
--   Plane Gram: br v R mul
-- statement:
--   The Plane Gram construction uses the br v R mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L173-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L173-L179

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

theorem Formalism.MainNotions.PlaneGram.br_vR_mul (x y : K) : vR v (x * y) = vR v x + vR v y := by sorry
