-- Prove2me | Theorems.hex_56.hex_ae.Thm_HeightCancellation_G_blk_apply
-- name    : HeightCancellation.G.blk_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:49:42.398767+00:00
-- url     : https://prove2.me/theorems/56ae8bdb-7278-5548-acd4-d90ee78063a9
-- title:
--   G: blk apply
-- statement:
--   The G construction uses the blk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/DetInvNe.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/DetInvNe.lean#L31-L33

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {R : Type} [CommRing R] {p q : ℕ}

theorem HeightCancellation.G.blk_apply (a : Matrix (Fin q) (Fin q) R) (b : Matrix (Fin p) (Fin p) R) (s t : Fin q ⊕ Fin p) :
    blk a b (blockEquiv p q s) (blockEquiv p q t) = Matrix.fromBlocks a 0 0 b s t := by sorry
