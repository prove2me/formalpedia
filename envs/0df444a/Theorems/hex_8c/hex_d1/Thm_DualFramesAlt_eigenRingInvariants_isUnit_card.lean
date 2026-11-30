-- Prove2me | Theorems.hex_8c.hex_d1.Thm_DualFramesAlt_eigenRingInvariants_isUnit_card
-- name    : DualFramesAlt.eigenRingInvariants.isUnit_card
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:26:06.047262+00:00
-- url     : https://prove2.me/theorems/8cd17cc7-d7f7-49b4-884d-a713ca9e5f5f
-- title:
--   eigen Ring Invariants: is Unit card
-- statement:
--   The eigen Ring Invariants construction uses the is Unit card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L461-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L461-L474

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
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
variable [IsDomain O]

theorem DualFramesAlt.eigenRingInvariants.isUnit_card {s e : ℕ} [NeZero s] (hes : e * s = l - 1) :
    IsUnit ((Fintype.card (rootsOfUnity s ℤ_[l]) : ℕ) : O) := by sorry
