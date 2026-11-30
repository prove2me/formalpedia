-- Prove2me | Theorems.hex_54.hex_0b.Thm_GlobalTheory_EigenGerm_coeff_dof_sub_mem
-- name    : GlobalTheory.EigenGerm.coeff_dof_sub_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:01:41.404113+00:00
-- url     : https://prove2.me/theorems/540bb647-aab6-5894-a374-5080955f7185
-- title:
--   Eigen Germ: coeff dof sub mem
-- statement:
--   The Eigen Germ construction uses the coeff dof sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffDofSubMem.lean#L204-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffDofSubMem.lean#L204-L257

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SubstMapAlgebraMap
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InvariantDerivAlongEndo
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGoodConst
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.JetSer
open ReciprocityTheory.ChartRestriction.G.Out (scal resTop)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
variable {d : ℕ} {𝒪 : Type} [CommRing 𝒪] [StarRing 𝒪]

theorem GlobalTheory.EigenGerm.coeff_dof_sub_mem {V O F : Type} [CommRing V] [CommRing O] [CommRing F] [Algebra ℚ F] [Algebra V F]
    (β : V →+* O) (io : O →+* F) (hio : Function.Injective io) (hβ : io.comp β = algebraMap V F) (I : Ideal O)
    (B : FB V d 𝒪) (a : 𝒪) (e : Fin d → O) (α yy : O) (hα : α ∈ I)
    (he : (dAct F B a).mulVec (fun i => io (e i)) = io α • fun i => io (e i)) (S : PS O 1 d)
    (hS : Dof (fun i => MvPowerSeries.map ((Ideal.Quotient.mk I).comp β) (B.G.F i))
        (fun i => Ideal.Quotient.mk I (e i)) (MvPowerSeries.map (Ideal.Quotient.mk I) S) =
      C (Ideal.Quotient.mk I yy) * MvPowerSeries.map (Ideal.Quotient.mk I) S)
    (r : PS V 1 d) (κ : V) (k : ℕ) (f : PS F 1 d)
    (hf : f = C (algebraMap V F κ) * MvPowerSeries.map io S *
      MvPowerSeries.map (algebraMap V F) (ev (n := 1) ![B.A.act a] r) ^ k) (mo) :
    ∃ x ∈ I, coeff mo (Dof (B.FK F) (fun i => io (e i)) f - C (io yy) * f) = io x := by sorry
