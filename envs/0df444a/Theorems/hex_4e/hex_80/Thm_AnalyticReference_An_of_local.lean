-- Prove2me | Theorems.hex_4e.hex_80.Thm_AnalyticReference_An_of_local
-- name    : AnalyticReference.An.of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:55:41.466187+00:00
-- url     : https://prove2.me/theorems/4e80365a-c19d-5863-9038-f519b21be84e
-- title:
--   An: of local
-- statement:
--   The An construction uses the of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/OneLeDimFl.lean#L51-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/OneLeDimFl.lean#L51-L213

import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Definitions.hex_e7.hex_ed.Def_Development_WeilBound_CoreStatements_CentralCharts_CommonMembers
import Definitions.hex_53.hex_de.Def_Development_WeilBound_CoreStatements_CentralCharts_IsPosPotBlock
import Definitions.hex_b4.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsArithVarOfSncModelStatement
import Definitions.hex_e9.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerBoundHeightOnBoundaryStatement
import Definitions.hex_eb.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsClosedStatement
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFinsetOfMemNhds
import Definitions.hex_38.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_OneLeDimFl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_69.Thm_GlobalTheory_AbelianExp_HolOn_of_local
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_30.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_inv
import Theorems.hex_c7.hex_d7.Thm_GlobalTheory_DenseFibreIso_of_local
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_76.hex_76.Thm_GlobalTheory_MapToProj_Propor_of_local
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_6a.hex_c1.Thm_GlobalTheory_SecRingIso_Corresp_of_local
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_0c.hex_75.Thm_GlobalTheory_WeightGen_HasGen_of_local
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_4b.hex_1f.Thm_PositivityTheory_Xgp_W_HasVal_inv
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB Filter Topology Metric

theorem AnalyticReference.An.of_local (hI : PB.Inputs) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
    (hp : 1 ≤ D.p) (hq : 1 ≤ D.q) (G : RefGeo Y) (sing : RootIx D → HermLine G.J)
    (hdeg : ∀ r, (sing r).a = G.xdeg r) (hhodge : ∀ r, G.Fl.IsHodgeLine r (G.e r) (sing r))
    (hconj : ∀ r, IsConjInvariantH (sing r))
    (hloc : ∀ (χ : SncChart (mCoordIdeal G.y) (Top.dimFl (CMType H) (D.p + D.q)) (mcPts G.bd)) (τ : CMType H)
      (i : Fin (D.p + D.q)),
      Tame χ.a (fun t => -∑ k ∈ Finset.Iic i, Real.log ((sing (τ, k)).h (χ.γ t))) ∧
      (χ.a = 0 → PshAt0 (fun t => -∑ k ∈ Finset.Iic i, Real.log ((sing (τ, k)).h (χ.γ t))) ∧
        ((i : ℕ) + 1 = D.p + D.q → PshAt0 fun t => ∑ k ∈ Finset.Iic i, Real.log ((sing (τ, k)).h (χ.γ t))))) :
    ∃ A : G.An, (∃ inv : A.Sys.X → A.Re.R.X, ReciprocityTheory.AnForm.M.HoloMap A.Sys.A A.Re.R.A inv ∧
      ∀ x, inv (A.Re.π x) = x) := by sorry
