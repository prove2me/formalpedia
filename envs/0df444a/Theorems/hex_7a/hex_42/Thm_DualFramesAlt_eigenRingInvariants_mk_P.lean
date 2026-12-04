-- Prove2me | Theorems.hex_7a.hex_42.Thm_DualFramesAlt_eigenRingInvariants_mk_P
-- name    : DualFramesAlt.eigenRingInvariants.mk_P
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:22:55.771664+00:00
-- url     : https://prove2.me/theorems/7a420886-2c24-5339-926c-407b79d1ffc5
-- title:
--   eigen Ring Invariants: mk P
-- statement:
--   The eigen Ring Invariants construction uses the mk P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L555-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L555-L558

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

theorem DualFramesAlt.eigenRingInvariants.mk_P {s : ℕ} {ζ : O} (hζ : IsPrimitiveRoot ζ l) :
    Ideal.Quotient.mk (Ia (ζ - 1)) (toO (piP l s)) = Ideal.Quotient.mk (Ia (ζ - 1)) (C (vp l s ζ)) := by sorry
