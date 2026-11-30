-- Prove2me | Theorems.hex_48.hex_f6.Thm_DualFramesAlt_eigenRingInvariants_ev_inj
-- name    : DualFramesAlt.eigenRingInvariants.ev_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:50:27.835084+00:00
-- url     : https://prove2.me/theorems/48f683fd-795f-40e0-b6e2-37c068fcfae3
-- title:
--   eigen Ring Invariants: ev inj
-- statement:
--   The eigen Ring Invariants construction uses the ev inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L47-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L47-L73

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
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem DualFramesAlt.eigenRingInvariants.ev_inj {a : O} (ha : a ∈ IsLocalRing.maximalIdeal O) {c c' : O}
    (h : Ideal.Quotient.mk (Ia a) (C c) = Ideal.Quotient.mk (Ia a) (C c')) : c = c' := by sorry
