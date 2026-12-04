-- Prove2me | Theorems.hex_ac.hex_bb.Thm_DualFramesAlt_eigenRingInvariants_mk_prod_brk
-- name    : DualFramesAlt.eigenRingInvariants.mk_prod_brk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:22:58.080657+00:00
-- url     : https://prove2.me/theorems/acbb5db7-435b-591d-a8a1-90b2dccde2b8
-- title:
--   eigen Ring Invariants: mk prod brk
-- statement:
--   The eigen Ring Invariants construction uses the mk prod brk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L243-L247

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
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O] {a ζ : O}
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)

theorem DualFramesAlt.eigenRingInvariants.mk_prod_brk (haζ : 1 + a = ζ) (hζ : IsPrimitiveRoot ζ l) (S : Finset ℤ_[l]) :
    Ideal.Quotient.mk (Ia a) (toO (∏ ω ∈ S, brk l ω)) =
      Ideal.Quotient.mk (Ia a) (C (∏ ω ∈ S, (ζ ^ (PadicInt.toZMod ω).val - 1))) := by sorry
