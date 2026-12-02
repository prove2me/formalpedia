-- Prove2me | Theorems.hex_6a.hex_40.Thm_Formalism_L2_G_Pend_lenLat_edge
-- name    : Formalism.L2.G.Pend.lenLat_edge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:36.01041+00:00
-- url     : https://prove2.me/theorems/6a40f72f-8c27-53fa-b911-f7f3b80ee3a8
-- title:
--   Pend: len Lat edge
-- statement:
--   The Pend construction uses the len Lat edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L169-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L169-L181

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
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

theorem Formalism.L2.G.Pend.lenLat_edge [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W Qq] {p n' r k : ℕ}
    (hp : Irreducible (p : W)) (hcard : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n') (hp2 : 2 ≤ p) (hn : 0 < n')
    (e : Edge W Qq k) (he : IsEdge p n' r e) : lenLat W p e.src = lenLat W p e.tgt - r := by sorry
