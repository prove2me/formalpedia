-- Prove2me | Theorems.hex_9e.hex_50.Thm_Formalism_MainNotions_flipOneThree_Pf_smithP
-- name    : Formalism.MainNotions.flipOneThree.Pf.smithP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:03:35.596743+00:00
-- url     : https://prove2.me/theorems/9e5058df-76a8-58f4-99fe-7d18f37f3873
-- title:
--   Pf: smith P
-- statement:
--   The Pf construction uses the smith P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PbSmithLam.lean#L71-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PbSmithLam.lean#L71-L94

import Definitions.hex_96.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_GrowthOfBasic
import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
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

theorem Formalism.MainNotions.flipOneThree.Pf.smithP : SmithP := by sorry
