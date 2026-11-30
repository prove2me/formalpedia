-- Prove2me | Theorems.hex_c5.hex_75.Thm_Formalism_MainNotions_flipOneThree_Pf_weylDim_cov
-- name    : Formalism.MainNotions.flipOneThree.Pf.weylDim_cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:18:08.365866+00:00
-- url     : https://prove2.me/theorems/c575c563-4d96-5932-8e7b-83ab2f857d8b
-- title:
--   Pf: weyl Dim cov
-- statement:
--   The Pf construction uses the weyl Dim cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankTensor.lean#L135-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankTensor.lean#L135-L145

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
import Definitions.hex_b4.hex_f6.Def_Formalism_PolynomialDimension_MultinomialDepth_WeylDimPosOfAntitone
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.weylDim_cov (m d : ℕ) :
    weylDim (m + 2) (Fin.cons (d : ℤ) (Fin.snoc (fun _ : Fin m => (d : ℤ)) 0)) = (dimPol (m + 1) d : ℚ) := by sorry
