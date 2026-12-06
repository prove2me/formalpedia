-- Prove2me | Theorems.hex_60.hex_e4.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_vaddInv_bot_prod
-- name    : PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.vaddInv_bot_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:55:11.307486+00:00
-- url     : https://prove2.me/theorems/60e4e626-aa6e-5f7b-8058-89762d7bbb1f
-- title:
--   Coord K: vadd Inv bot prod
-- statement:
--   The Coord K construction uses the vadd Inv bot prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/VaddInvBotProd.lean#L53-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/VaddInvBotProd.lean#L53-L71

import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK

theorem PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.vaddInv_bot_prod {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableAdd Y] (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (Δ : AddSubgroup Y)
    (hν : ∀ y ∈ Δ, MeasurePreserving (fun z => y + z) ν ν) :
    VAddInvariantMeasure ((⊥ : AddSubgroup X).prod Δ) (X × Y) (μ.prod ν) := by sorry
