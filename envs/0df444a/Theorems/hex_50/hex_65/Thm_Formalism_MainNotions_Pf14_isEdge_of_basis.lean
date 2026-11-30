-- Prove2me | Theorems.hex_50.hex_65.Thm_Formalism_MainNotions_Pf14_isEdge_of_basis
-- name    : Formalism.MainNotions.Pf14.isEdge_of_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:34:15.329084+00:00
-- url     : https://prove2.me/theorems/5065cf25-b5b4-4e5e-a789-1e407baa0511
-- title:
--   Pf14: is Edge of basis
-- statement:
--   The Pf14 construction uses the is Edge of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L141-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean#L141-L221

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.Pf14.isEdge_of_basis [IsDomain W] [IsFractionRing W Qq] (p n' r : ℕ) (hp0 : (p : W) ≠ 0)
    (hcard : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n') (hr : r ≤ k) (e : Edge W Qq k)
    (B : Matrix (Fin k) (Fin k) Qq) (hB : IsEdgeBasis p r e B) : IsEdge p n' r e := by sorry
