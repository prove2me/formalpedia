-- Prove2me | Theorems.hex_58.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_PB_BMx_gb_omEmb
-- name    : GlobalTheory.CompanionTheory.Ar.PB.BMx.gb_omEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:25:01.646616+00:00
-- url     : https://prove2.me/theorems/58dc1674-c634-5605-a533-bbc59f4e3824
-- title:
--   BMx: gb om Emb
-- statement:
--   The BMx construction uses the gb om Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BaseMetricExistsOfGiven.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BaseMetricExistsOfGiven.lean#L88-L90

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_34.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedAtlasSncSectionStatement
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_eb.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsClosedStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_18.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBoundsStatement
import Definitions.hex_b4.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsArithVarOfSncModelStatement
import Definitions.hex_e9.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerBoundHeightOnBoundaryStatement
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFiniteFrameCoverStatement
import Definitions.hex_49.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelFrameHeightComparisonStatement
import Definitions.hex_cc.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelGlobalHeightIdentityStatement
import Definitions.hex_9e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CutoffFunctionOnCompatibleAtlasStatement
import Definitions.hex_57.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockGBlockDiagPosDefStatement
import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalHoloIsPeriodGramBlockGBaseGramStatement
import Definitions.hex_8f.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelHeightLowerEstimateStatement
import Definitions.hex_71.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelResolutionIntegrabilityStatement
import Definitions.hex_55.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricExistsOfGiven
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {M : FlagModel y (CMType H) (D.p + D.q) D.p} {𝔐 : HodgeCpt Y S M.x}

theorem GlobalTheory.CompanionTheory.Ar.PB.BMx.gb_omEmb (tie : FlagTie M 𝔐) (F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk) (τ : CMType H) (a : Fin D.q) :
    gb tie F τ (omEmb D.p D.q a) = (dualFam tie F τ a : 𝔐.Li) := by sorry
