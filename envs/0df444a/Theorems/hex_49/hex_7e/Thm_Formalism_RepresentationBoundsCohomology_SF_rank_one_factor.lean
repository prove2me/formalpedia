-- Prove2me | Theorems.hex_49.hex_7e.Thm_Formalism_RepresentationBoundsCohomology_SF_rank_one_factor
-- name    : Formalism.RepresentationBoundsCohomology.SF.rank_one_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:53:03.639982+00:00
-- url     : https://prove2.me/theorems/497e94d1-57d3-4ab2-a773-dc3018b867a5
-- title:
--   SF: rank one factor
-- statement:
--   The SF construction uses the rank one factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/SurjectionOfRankOneIdempotent.lean#L32-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/SurjectionOfRankOneIdempotent.lean#L32-L91

import Definitions.hex_15.hex_fc.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_SurjectionRankOneIdempotent
import Definitions.hex_50.hex_81.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Normal
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.ringDataObjects

theorem Formalism.RepresentationBoundsCohomology.SF.rank_one_factor (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (n : Type) [Fintype n]
    [DecidableEq n] (e : Matrix n n O) (he : e * e = e)
    (hrk : (e.map (algebraMap O (FractionRing O))).rank = 1) :
    ∃ v w : n → O, (∀ i j, e i j = v i * w j) ∧ ∑ j, w j * v j = 1 := by sorry
