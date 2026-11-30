-- Prove2me | Theorems.hex_53.hex_67.Thm_DualFramesAlt_eigenRingInvariants_card_roots
-- name    : DualFramesAlt.eigenRingInvariants.card_roots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:22:55.673954+00:00
-- url     : https://prove2.me/theorems/5367bb4d-3e73-50e3-b272-d1ba96c88654
-- title:
--   eigen Ring Invariants: card roots
-- statement:
--   The eigen Ring Invariants construction uses the card roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L456-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L456-L459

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

theorem DualFramesAlt.eigenRingInvariants.card_roots {s e : ℕ} [NeZero s] (hes : e * s = l - 1) : Fintype.card (rootsOfUnity s ℤ_[l]) = s := by sorry
