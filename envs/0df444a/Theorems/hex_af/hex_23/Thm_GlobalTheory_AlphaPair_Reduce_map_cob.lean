-- Prove2me | Theorems.hex_af.hex_23.Thm_GlobalTheory_AlphaPair_Reduce_map_cob
-- name    : GlobalTheory.AlphaPair.Reduce.map_cob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:56.979693+00:00
-- url     : https://prove2.me/theorems/af236566-add1-548c-961f-cf74246c0b7d
-- title:
--   Reduce: map cob
-- statement:
--   The Reduce construction uses the map cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DegenerateDirectionOfNotNondegenerate.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/DegenerateDirectionOfNotNondegenerate.lean#L50-L58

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

theorem GlobalTheory.AlphaPair.Reduce.map_cob (ψ : R →+* S) (F : Fin d → PS R 2 d) (hF : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (b : PS R 1 d) :
    MvPowerSeries.map ψ (cob F b) = cob (fun i => MvPowerSeries.map ψ (F i)) (MvPowerSeries.map ψ b) := by sorry
