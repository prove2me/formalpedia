-- Prove2me | Theorems.hex_9f.hex_36.Thm_Formalism_MainNotions_StandardLattice_family_part_five_explicit_holds
-- name    : Formalism.MainNotions.StandardLattice.family_part_five_explicit_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:11:31.42624+00:00
-- url     : https://prove2.me/theorems/9f367722-6ae6-50ac-8a63-3d0faaf56bea
-- title:
--   Standard Lattice: family part five explicit holds
-- statement:
--   The Standard Lattice construction uses the family part five explicit holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveExplicitHolds.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveExplicitHolds.lean#L19-L29

import Definitions.hex_3e.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogWeightMinusLogBBound
import Definitions.hex_21.hex_fc.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogFactorialProductDifference
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.family_part_five_explicit_holds {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : FamilyVandermondeCountBound Fm := by sorry
