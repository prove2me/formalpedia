-- Prove2me | Theorems.hex_4c.hex_b1.Thm_Formalism_MainNotions_flipOneThree_Pf_highest_weight_first_entry
-- name    : Formalism.MainNotions.flipOneThree.Pf.highest_weight_first_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:28.274065+00:00
-- url     : https://prove2.me/theorems/4cb130c8-822f-5d0c-a2d7-dbf44482254c
-- title:
--   Pf: highest weight first entry
-- statement:
--   The Pf construction uses the highest weight first entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsIffIntegral.lean#L194-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsIffIntegral.lean#L194-L207

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem Formalism.MainNotions.flipOneThree.Pf.highest_weight_first_entry (k : ℕ) (ν : Fin (k + 1) → ℕ) (hν : Antitone ν) : Row0 (hw K (le_refl (k + 1)) ν) (ν 0) := by sorry
