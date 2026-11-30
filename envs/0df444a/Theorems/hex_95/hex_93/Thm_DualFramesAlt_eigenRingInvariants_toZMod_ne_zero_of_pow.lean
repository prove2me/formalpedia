-- Prove2me | Theorems.hex_95.hex_93.Thm_DualFramesAlt_eigenRingInvariants_toZMod_ne_zero_of_pow
-- name    : DualFramesAlt.eigenRingInvariants.toZMod_ne_zero_of_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:30:50.424093+00:00
-- url     : https://prove2.me/theorems/95934e47-eca1-5542-8509-1603148e5be1
-- title:
--   eigen Ring Invariants: to ZMod ne zero of pow
-- statement:
--   The eigen Ring Invariants construction uses the to ZMod ne zero of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L275-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L275-L280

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

theorem DualFramesAlt.eigenRingInvariants.toZMod_ne_zero_of_pow {s : ℕ} (hs : 0 < s) {ω : ℤ_[l]} (hω : ω ^ s = 1) :
    PadicInt.toZMod ω ≠ 0 := by sorry
