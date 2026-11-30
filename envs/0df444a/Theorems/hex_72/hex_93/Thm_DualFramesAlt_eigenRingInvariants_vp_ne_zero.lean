-- Prove2me | Theorems.hex_72.hex_93.Thm_DualFramesAlt_eigenRingInvariants_vp_ne_zero
-- name    : DualFramesAlt.eigenRingInvariants.vp_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:45.884896+00:00
-- url     : https://prove2.me/theorems/72939718-51d9-59fb-85d4-9931bd4eb4eb
-- title:
--   eigen Ring Invariants: vp ne zero
-- statement:
--   The eigen Ring Invariants construction uses the vp ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L573-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L573-L580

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

theorem DualFramesAlt.eigenRingInvariants.vp_ne_zero {s e : ℕ} (hes : e * s = l - 1) {ζ : O} (hζ : IsPrimitiveRoot ζ l) :
    vp l s ζ ≠ 0 := by sorry
