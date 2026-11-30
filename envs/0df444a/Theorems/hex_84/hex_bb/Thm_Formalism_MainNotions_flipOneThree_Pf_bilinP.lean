-- Prove2me | Theorems.hex_84.hex_bb.Thm_Formalism_MainNotions_flipOneThree_Pf_bilinP
-- name    : Formalism.MainNotions.flipOneThree.Pf.bilinP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:37.272897+00:00
-- url     : https://prove2.me/theorems/84bbbb6f-d9da-545e-8537-729566d7991c
-- title:
--   Pf: bilin P
-- statement:
--   The Pf construction uses the bilin P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DetFactsP.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/DetFactsP.lean#L12-L31

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_60.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ImportsAlt
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_b5.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsP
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
open scoped TensorProduct

theorem Formalism.MainNotions.flipOneThree.Pf.bilinP : BilinP := by sorry
