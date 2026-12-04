-- Prove2me | Theorems.hex_7f.hex_c2.Thm_PositivityTheory_UnitarySelfGeneration_RA_pt_frame
-- name    : PositivityTheory.UnitarySelfGeneration.RA.pt_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:50.229455+00:00
-- url     : https://prove2.me/theorems/7fc243f1-5a2d-5ee4-83b0-4b637c477fcc
-- title:
--   RA: pt frame
-- statement:
--   The RA construction uses the pt frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchA.lean#L157-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchA.lean#L157-L214

import Mathlib
import Definitions.hex_33.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameLocalBound
import Definitions.hex_dc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangularStatement
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_28.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCompactificationInteriorPoint
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_BcExAll
import Definitions.hex_e6.hex_5a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchA
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open AlgebraicGeometry CategoryTheory
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.RA
open GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.FrameValue
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {SS : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}
set_option maxHeartbeats 400000

theorem PositivityTheory.UnitarySelfGeneration.RA.pt_frame (Fr : Small.GenFrame Or) (F : Type) [Field F] [Algebra c.F F] (zC : Sp F ⟶ Or.𝔐.X) (q : TRing c.F)
    (φ : letI := Small.cstAlg Or; q.R →ₐ[c.F] RM.Ω) (yq : FrPt Xo c q.R)
    (hφ : letI := Small.cstAlg Or; FrMap φ yq Fr.y₀) (ψ : q.R →ₐ[c.F] F) (y : FrPt Xo c F)
    (hψ : FrMap ψ yq y) (hr : ∀ r, ValAt Or.𝔐.ξ zC (φ r) (ψ r)) :
    zC ≫ Or.𝔐.f = Small.ptY Y y ∧ ∀ s i, ∃ v : epsAt zC ⟶ Or.𝔐.t.G, Or.𝔐.M.ValAt zC (Or.Fl.b s i) v ∧
      v.left ≫ Or.𝔐.m.φ = Small.tanY Y y (Small.labelC s) (Small.labelFin Dw s i) := by sorry
