-- Prove2me | Theorems.hex_8d.hex_0d.Thm_GlobalTheory_UpMeas_exists_straightening
-- name    : GlobalTheory.UpMeas.exists_straightening
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:39.675032+00:00
-- url     : https://prove2.me/theorems/8d0dfffa-d825-51d4-ad96-5888785f9609
-- title:
--   Up Meas: exists straightening
-- statement:
--   The Up Meas construction uses the exists straightening property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryIntegralOffStrata.lean#L54-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryIntegralOffStrata.lean#L54-L109

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivative
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryIntegralOffStrata
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UpMeas
open Set Filter Topology MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.TruncCoord GlobalTheory.RegToResolution
open scoped ENNReal
variable {d n : ℕ} {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

theorem GlobalTheory.UpMeas.exists_straightening (A : FinHolAtlas d X) {u : M → X} (hu : IsInducing u)
    (e : OpenPartialHomeomorph M (Fin n → ℂ)) {y : M} (hy : y ∈ e.source)
    (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (hχ : IsCompatChart A χ) (hχy : u y ∈ χ.source)
    (hF : AnalyticAt ℂ (χ ∘ u ∘ e.symm) (e y)) (hinj : Function.Injective (fderiv ℂ (χ ∘ u ∘ e.symm) (e y)))
    {Z W : Set X} (hW : IsOpen W) (hyW : u y ∈ W) (hZ : W ∩ range u = W ∩ Z) :
    ∃ ψ, IsStraightening A Z n ψ ∧ u y ∈ ψ.source ∧
      ∀ m, u m ∈ ψ.source → m ∈ e.source ∧ u m ∈ Z ∧ ψ (u m) = padZero n d (e m) := by sorry
