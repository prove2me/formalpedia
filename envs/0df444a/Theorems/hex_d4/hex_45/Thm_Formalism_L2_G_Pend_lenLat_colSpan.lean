-- Prove2me | Theorems.hex_d4.hex_45.Thm_Formalism_L2_G_Pend_lenLat_colSpan
-- name    : Formalism.L2.G.Pend.lenLat_colSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:47:09.775054+00:00
-- url     : https://prove2.me/theorems/d445542a-3aed-5636-ad6f-85fe6a497121
-- title:
--   Pend: len Lat col Span
-- statement:
--   The Pend construction uses the len Lat col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean#L126-L133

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

theorem Formalism.L2.G.Pend.lenLat_colSpan [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W Qq] {p : ℕ}
    (hp : Irreducible (p : W)) {k : ℕ} (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    lenLat W p (colSpan W g) = -ordP W p g.det := by sorry
