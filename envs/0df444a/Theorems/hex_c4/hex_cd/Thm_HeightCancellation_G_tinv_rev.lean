-- Prove2me | Theorems.hex_c4.hex_cd.Thm_HeightCancellation_G_tinv_rev
-- name    : HeightCancellation.G.tinv_rev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:13.2625+00:00
-- url     : https://prove2.me/theorems/c4cdf07f-f996-5ed4-996b-4fb3a9f8f8c5
-- title:
--   G: tinv rev
-- statement:
--   The G construction uses the tinv rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/DetInvNe.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/JacobiBlockDeterminants/DetInvNe.lean#L113-L114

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
variable {F : Type} [Field F] {r : ℕ}

theorem HeightCancellation.G.tinv_rev (A : Matrix (Fin r) (Fin r) F) : (A.submatrix Fin.rev Fin.rev)ᵀ⁻¹ = Aᵀ⁻¹.submatrix Fin.rev Fin.rev := by sorry
