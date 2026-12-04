-- Prove2me | Theorems.hex_ad.hex_82.Thm_GlobalTheory_FormalTorsion_map_bound
-- name    : GlobalTheory.FormalTorsion.map_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:53.165726+00:00
-- url     : https://prove2.me/theorems/ad820b4c-99a3-5e65-afa4-5c8d27795253
-- title:
--   Formal Torsion: map bound
-- statement:
--   The Formal Torsion construction uses the map bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/MapPderiv.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/MapPderiv.lean#L27-L51

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_TwoChartSt
import Definitions.hex_af.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NonemptyTensorQuotientEquiv
import Definitions.hex_24.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsAdicCompleteOfFgOfNatCastMem
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AlgHomDualNumberExt
import Definitions.hex_23.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MapMaximalIdealEqKerMapResidue
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_DetJacobianFormalMulNEqPowMulUnitStatement
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_a6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MulFConstAndMap
import Definitions.hex_dd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsReducedGenericFibreOfIsReduced
import Definitions.hex_e2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLawChartFiniteHeightSpecialFibreStatement
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FinEtaleFormallyUnramified
import Definitions.hex_4a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MapPderiv
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalTorsion

theorem GlobalTheory.FormalTorsion.map_bound {R S σ κ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : κ → MvPowerSeries σ R)
    (I : Ideal R) (M : ℕ)
    (h : Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) ^ M ≤
      Ideal.span (Set.range f) ⊔ Ideal.map (MvPowerSeries.C : R →+* MvPowerSeries σ R) I) :
    Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ S)) ^ M ≤
      Ideal.span (Set.range fun j => MvPowerSeries.map φ (f j)) ⊔
        Ideal.map (MvPowerSeries.C : S →+* MvPowerSeries σ S) (Ideal.map φ I) := by sorry
