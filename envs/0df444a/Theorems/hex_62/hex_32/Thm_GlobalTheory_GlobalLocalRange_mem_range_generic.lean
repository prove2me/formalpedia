-- Prove2me | Theorems.hex_62.hex_32.Thm_GlobalTheory_GlobalLocalRange_mem_range_generic
-- name    : GlobalTheory.GlobalLocalRange.mem_range_generic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:08:10.517978+00:00
-- url     : https://prove2.me/theorems/6232cf83-afc8-588a-8c29-5d981447d172
-- title:
--   Global Local Range: mem range generic
-- statement:
--   The Global Local Range construction uses the mem range generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcComparison.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcComparison.lean#L9-L40

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcComparison
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_e0.Thm_GlobalTheory_SS_StrictGrp_mem_range_generic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GlobalLocalRange

theorem GlobalTheory.GlobalLocalRange.mem_range_generic {F : Type} [Field F] [NumberField F] (V : ValuationSubring F) (bV : 𝓞 F →+* V)
    (hbV : ∀ x, ((bV x : V) : F) = (x : F)) (v : Sp V)
    (h : spMap bV v ∈ Set.range (spMap (algebraMap (𝓞 F) F))) : v ∈ Set.range (spMap V.subtype) := by sorry
