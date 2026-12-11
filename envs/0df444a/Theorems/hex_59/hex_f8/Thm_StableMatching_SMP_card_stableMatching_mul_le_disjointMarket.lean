-- Prove2me | Theorems.hex_59.hex_f8.Thm_StableMatching_SMP_card_stableMatching_mul_le_disjointMarket
-- name    : StableMatching.SMP.card_stableMatching_mul_le_disjointMarket
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:48:20.506661+00:00
-- url     : https://prove2.me/theorems/59f8823c-ee1e-5686-9a24-75007f7d5c08
-- title:
--   Product lower bound for the disjoint market
-- statement:
--   If $N_I,N_J$ count stable matchings in markets $I,J$, the disjoint market has at least their product:
--
--   $$
--   N_I N_J\le N_{I\sqcup J}.
--   $$
--
--   This provides a supermultiplicative construction for stable matching counts.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/DisjointMarket.lean#L113-L118
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

variable {k l : ℕ}

theorem StableMatching.SMP.card_stableMatching_mul_le_disjointMarket (I : SMP k) (J : SMP l) :
    Fintype.card I.StableMatching * Fintype.card J.StableMatching ≤
      Fintype.card (I.disjointMarket J).StableMatching := by sorry
