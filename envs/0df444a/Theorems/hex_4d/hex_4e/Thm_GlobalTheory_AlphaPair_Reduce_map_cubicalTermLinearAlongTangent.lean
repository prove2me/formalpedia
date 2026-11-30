-- Prove2me | Theorems.hex_4d.hex_4e.Thm_GlobalTheory_AlphaPair_Reduce_map_cubicalTermLinearAlongTangent
-- name    : GlobalTheory.AlphaPair.Reduce.map_cubicalTermLinearAlongTangent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:55.201227+00:00
-- url     : https://prove2.me/theorems/4d4e3810-5928-5b6f-a4af-ea28298d00d2
-- title:
--   Reduce: map cubical Term Linear Along Tangent
-- statement:
--   The Reduce construction uses the map cubical Term Linear Along Tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DegenerateDirectionOfNotNondegenerate.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DegenerateDirectionOfNotNondegenerate.lean#L60-L65

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_41.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DegenerateDirectionOfNotNondegenerate
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.Reduce
open Formalism.MainNotions.ModuliIntegralCharts.H1.FBMap
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

theorem GlobalTheory.AlphaPair.Reduce.map_cubicalTermLinearAlongTangent (ψ : R →+* S) (ph2 : PS R 3 d) (u : Fin d → R) :
    MvPowerSeries.map ψ (c2 ph2 u) = c2 (MvPowerSeries.map ψ ph2) (fun i => ψ (u i)) := by sorry
