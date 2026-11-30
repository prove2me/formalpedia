-- Prove2me | Theorems.hex_c0.hex_dc.Thm_DualFramesAlt_eigenRingInvariants_map_residue_X_sub_C
-- name    : DualFramesAlt.eigenRingInvariants.map_residue_X_sub_C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:49:51.868211+00:00
-- url     : https://prove2.me/theorems/c0dc565e-16a4-414f-9b73-6648f588f787
-- title:
--   eigen Ring Invariants: map residue X sub C
-- statement:
--   The eigen Ring Invariants construction uses the map residue X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L18-L20

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries
variable {O : Type*} [CommRing O] [IsLocalRing O]

theorem DualFramesAlt.eigenRingInvariants.map_residue_X_sub_C {a : O} (ha : a ∈ IsLocalRing.maximalIdeal O) :
    (X - C a : PowerSeries O).map (IsLocalRing.residue O) = X := by sorry
