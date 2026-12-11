-- Prove2me | Theorems.hex_88.hex_44.Thm_StableMatching_SMP_StableMatching_restrictStable_injective
-- name    : StableMatching.SMP.StableMatching.restrictStable_injective
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:48:07.243932+00:00
-- url     : https://prove2.me/theorems/8844ccd3-727e-5bc7-8513-8ff374712c93
-- title:
--   Restriction to a submarket is injective with the outside fixed
-- statement:
--   Fix a stable matching $\mu$ and a finite set $Y$ of its men. On the subtype of stable matchings agreeing with $\mu$ outside $Y$, restriction to the induced submarket is injective:
--
--   $$
--   \operatorname{restrict}_{\mu,Y}(N)=\operatorname{restrict}_{\mu,Y}(P)\implies N=P.
--   $$
--
--   The submarket uses the women paired to $Y$ by $\mu$.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Basic/Submarket.lean#L115-L132
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.StableMatching

variable {n : ℕ}

variable {smp : SMP n}

theorem StableMatching.SMP.StableMatching.restrictStable_injective (μ : smp.StableMatching) (Y : Finset smp.Man) :
    Function.Injective (μ.restrictStable Y) := by sorry
