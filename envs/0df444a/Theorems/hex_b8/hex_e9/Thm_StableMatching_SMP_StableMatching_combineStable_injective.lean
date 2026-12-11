-- Prove2me | Theorems.hex_b8.hex_e9.Thm_StableMatching_SMP_StableMatching_combineStable_injective
-- name    : StableMatching.SMP.StableMatching.combineStable_injective
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:47:54.054714+00:00
-- url     : https://prove2.me/theorems/b8e90965-a562-5d5d-9c5d-2c5e5a39135d
-- title:
--   Combining stable matchings of disjoint markets is injective
-- statement:
--   For markets $I,J$, the operation combining their stable matchings inside their disjoint market is injective:
--
--   $$
--   \operatorname{combine}(M_I,M_J)=\operatorname{combine}(N_I,N_J)\implies(M_I,M_J)=(N_I,N_J).
--   $$
--
--   This comparison uses the constructed disjoint-market embeddings.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/DisjointMarket.lean#L96-L111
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

theorem StableMatching.SMP.StableMatching.combineStable_injective (I : SMP k) (J : SMP l) :
    Function.Injective (fun x : I.StableMatching × J.StableMatching =>
      x.1.combineStable x.2) := by sorry
