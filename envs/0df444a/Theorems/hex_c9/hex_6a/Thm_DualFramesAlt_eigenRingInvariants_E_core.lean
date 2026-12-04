-- Prove2me | Theorems.hex_c9.hex_6a.Thm_DualFramesAlt_eigenRingInvariants_E_core
-- name    : DualFramesAlt.eigenRingInvariants.E_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:42.366644+00:00
-- url     : https://prove2.me/theorems/c96acf56-2bfb-5086-a2e6-c8804ca572a2
-- title:
--   eigen Ring Invariants: E core
-- statement:
--   The eigen Ring Invariants construction uses the E core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L644-L674
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L644-L674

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem DualFramesAlt.eigenRingInvariants.E_core {s e : ℕ} (hes : e * s = l - 1) {ζ0 : O} (hζ0 : IsPrimitiveRoot ζ0 l)
    (hmax : (algebraMap ℤ_[l] O) l ∈ IsLocalRing.maximalIdeal O) :
    ∃ w, IsUnit w ∧ ∏ r ∈ (PRt l O).image (vp l s), (toO (piP l s) - C r) =
      toO (∑ j ∈ Finset.range l, (1 + X : PowerSeries ℤ_[l]) ^ j) * w := by sorry
