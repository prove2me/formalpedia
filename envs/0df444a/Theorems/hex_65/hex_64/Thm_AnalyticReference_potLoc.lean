-- Prove2me | Theorems.hex_65.hex_64.Thm_AnalyticReference_potLoc
-- name    : AnalyticReference.potLoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T21:50:32.299308+00:00
-- url     : https://prove2.me/theorems/65646c00-dae2-5413-9a66-a9ca8bc984d4
-- title:
--   Analytic Reference: pot Loc
-- statement:
--   The Analytic Reference construction uses the pot Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PotLoc.lean#L42-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PotLoc.lean#L42-L99

import Definitions.hex_df.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_ContAtOfHoloOn
import Definitions.hex_0f.hex_9b.Def_Development_WeilBound_CoreStatements_FlagImmersions_CoordsOrbit
import Definitions.hex_0a.hex_0b.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsHolToOfLocal
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_08.hex_f8.Def_Development_WeilBound_CoreStatements_CentralCharts_PotLoc
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_26.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_EqvBy_symm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_ad.hex_65.Thm_RootFieldNumerics_potLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference
open AlgebraicGeometry CategoryTheory NumberField Filter Topology Matrix
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB RootFieldNumerics
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
open Pot

theorem AnalyticReference.potLoc (Gr : RefGeo Y) (An : Gr.An)
    (ψ : An.Sys.X → An.Re.R.X) (k : Fin An.Sys.A.n) (V : Set (Fin (Top.dimFl (CMType H) (D.p + D.q)) → ℂ))
    (z : (Fin (Top.dimFl (CMType H) (D.p + D.q)) → ℂ) → (Sp ℂ ⟶ Gr.𝔐.X)) (tr : RootIx D → Gr.Ω)
    (ν : RootIx D → (Fin (Top.dimFl (CMType H) (D.p + D.q)) → ℂ) → ℝ) :
    HoloMap An.Sys.A An.Re.R.A ψ → (∀ x, An.Re.π (ψ x) = x) → IsOpen V → V ⊆ (An.Sys.A.chart k).target →
    (∀ t ∈ V, (An.Sys.A.chart k).symm t ∈ An.Sys.open' ∧
      CoordsAt Gr.𝔐.ξ Gr.y (z t) (An.Re.R.lift (ψ ((An.Sys.A.chart k).symm t)) (ψ ((An.Sys.A.chart k).symm t))) ∧
      ∀ r, Gr.𝔐.M.IsGrNorm Gr.𝔐.t.PP.L (Gr.𝔐.V (HodgeCpt.rootIdx D r).1) (Gr.Fl.b (HodgeCpt.rootIdx D r).1)
        (HodgeCpt.rootIdx D r).2 (z t) (tr r) (ν r t)) →
    ∀ t₁ ∈ V, ∀ p : RootIx D, ∃ G : (Fin (Top.dimFl (CMType H) (D.p + D.q)) → ℂ) → ℂ, AnalyticAt ℂ G t₁ ∧ ∀ᶠ t in 𝓝 t₁,
      (An.Sys.potH (some p)).φ ((An.Sys.A.chart k).symm t₁) ((An.Sys.A.chart k).symm t) =
        ∑ i ∈ Finset.Iic p.2, (HodgeCpt.rootSgn D (p.1, i) : ℝ) * Real.log (ν (p.1, i) t) + (G t).re := by sorry
