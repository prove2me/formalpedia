-- Prove2me | Theorems.hex_af.hex_6f.Thm_Formalism_L2_G_Pend_ordP_mul_unit
-- name    : Formalism.L2.G.Pend.ordP_mul_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:10.802178+00:00
-- url     : https://prove2.me/theorems/af6fc58e-80be-59c4-9f3d-a24b6f830a8f
-- title:
--   Pend: ord P mul unit
-- statement:
--   The Pend construction uses the ord P mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L84-L87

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

theorem Formalism.L2.G.Pend.ordP_mul_unit [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W Qq] {p : ℕ}
    (hp : Irreducible (p : W)) {x : Qq} (hx : x ≠ 0) (u : Wˣ) : ordP W p (x * algebraMap W Qq u) = ordP W p x := by sorry
