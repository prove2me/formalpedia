-- Prove2me | Theorems.hex_4c.hex_86.Thm_GlobalTheory_T_chart_independent_degree_potential
-- name    : GlobalTheory.T.chart_independent_degree_potential
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:49:56.141256+00:00
-- url     : https://prove2.me/theorems/4c860dc3-53f7-596c-8611-ff781dde6189
-- title:
--   T: chart independent degree potential
-- statement:
--   The T construction uses the chart independent degree potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartIndependentDegreePotentialStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartIndependentDegreePotentialStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotential
import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_93.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotentialStatement
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_independent_degree_potential : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ} {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (A : FinHolAtlas Y.dim Z) (h : Z ≃ₜ Pts Y σ), (∀ j, ∃ c : GlobalTheory.AlgChart Y.str σ Y.dim, A.chart j = h.transOpenPartialHomeomorph c.finChart) → ∀ (Φ : Fin Y.dim → LocPot Z), (∀ i, IsPotential A (Φ i)) → ∀ (d : GlobalTheory.AlgChart Y.str σ Y.dim → Pts Y σ → ℝ), (∀ c c' y, y ∈ c.e.source → y ∈ c'.e.source → d c y = ‖transDet c.e c'.e y‖ ^ 2 * d c' y) → (∀ j (c : GlobalTheory.AlgChart Y.str σ Y.dim), A.chart j = h.transOpenPartialHomeomorph c.finChart → ∀ z ∈ (A.chart j).target, locDens A Φ j z = d c (c.finChart.symm z)) → (glueMeas (fun c : GlobalTheory.AlgChart Y.str σ Y.dim => c.e) fun c y => ENNReal.ofReal (((1 : ℤˣ) : ℤ) * d c y)).real Set.univ - (glueMeas (fun c : GlobalTheory.AlgChart Y.str σ Y.dim => c.e) fun c y => ENNReal.ofReal (((-1 : ℤˣ) : ℤ) * d c y)).real Set.univ = mInt A Φ (fun _ => 1) := by sorry
