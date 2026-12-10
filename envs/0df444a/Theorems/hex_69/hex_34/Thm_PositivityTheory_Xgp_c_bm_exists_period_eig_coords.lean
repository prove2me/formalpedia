-- Prove2me | Theorems.hex_69.hex_34.Thm_PositivityTheory_Xgp_c_bm_exists_period_eig_coords
-- name    : PositivityTheory.Xgp.c_bm_exists_period.eig_coords
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:18:59.904668+00:00
-- url     : https://prove2.me/theorems/69343a47-164f-5e97-80c9-809683fa90b3
-- title:
--   c bm exists period: eig coords
-- statement:
--   The c bm exists period construction uses the eig coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ChartPeriods.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ChartPeriods.lean#L22-L37

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_6c.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenDet
import Definitions.hex_37.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalPairSumGramBound
import Definitions.hex_14.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartHodgeMatrix
import Definitions.hex_ef.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryDiscMapEmbeddingFixed
import Definitions.hex_24.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeTangentCoordinates
import Definitions.hex_93.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocallyStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_99.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ChartPeriods
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_0b.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_eig_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open scoped Matrix ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem PositivityTheory.Xgp.c_bm_exists_period.eig_coords {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty)
    (i : Fin FU.n) {P : (FU.Di i).La →+ (Fin g → ℂ)} (hP : IsPeriod (FU.Di i) ty P) {w : Fin g → ℂ}
    {v : Sp (DualNumber ℂ) ⟶ Xo.univ.t.G.left} (hv : IsDerivAt0 (fun z => (FU.ex i P z).left) w v) (a : 𝓞 E) (cc : ℂ)
    (h : v ≫ (Xo.univ.t.act.act a).left = spMap (Tor.epsMul cc) ≫ v) (j : Fin g) : ty j (a : E) * w j = cc * w j := by sorry
