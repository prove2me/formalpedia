-- Prove2me | Theorems.hex_a0.hex_4d.Thm_Formalism_L2_G_Pend_unit_mul_zpow_congr_zpow_of_le
-- name    : Formalism.L2.G.Pend.unit_mul_zpow_congr_zpow_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:32:46.95061+00:00
-- url     : https://prove2.me/theorems/a04da25d-7f19-4707-8a7a-c046e750ef7e
-- title:
--   Pend: unit mul zpow congr zpow of le
-- statement:
--   The Pend construction uses the unit mul zpow congr zpow of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L27-L46

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}

theorem Formalism.L2.G.Pend.unit_mul_zpow_congr_zpow_of_le [IsDomain W] [IsFractionRing W Qq] {p : ℕ} (hp : Irreducible (p : W)) {n n' : ℤ} {u u' : Wˣ}
    (hle : n ≤ n') (h : algebraMap W Qq u * (p : Qq) ^ n = algebraMap W Qq u' * (p : Qq) ^ n') : n = n' := by sorry
