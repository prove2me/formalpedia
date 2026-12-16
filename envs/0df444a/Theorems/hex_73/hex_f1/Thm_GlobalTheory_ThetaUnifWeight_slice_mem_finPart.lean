-- Prove2me | Theorems.hex_73.hex_f1.Thm_GlobalTheory_ThetaUnifWeight_slice_mem_finPart
-- name    : GlobalTheory.ThetaUnifWeight.slice_mem_finPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:24:09.055157+00:00
-- url     : https://prove2.me/theorems/73f14e0a-df68-51c0-8ed0-06a965b31f94
-- title:
--   Theta Unif Weight: slice mem fin Part
-- statement:
--   The Theta Unif Weight construction uses the slice mem fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyBoundedUniformly.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyBoundedUniformly.lean#L82-L97

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnif
import Definitions.hex_88.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyBoundedUniformly
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_AdelicHaarPure_finPart
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnifWeight
open GlobalTheory.HeisSchA GlobalTheory.XTermDecay GlobalTheory.DiffDecay GlobalTheory.ThKSoDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThetaUnifWeight.slice_mem_finPart {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W)
    (y : Fin n × Fin d → mixedEmbedding.mixedSpace F) : ∀ Φ ∈ M.So B.ψ B.τ₁,
    (fun z : Fin n × Fin d → Af F => Φ fun i => mk ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (y i)) (z i)) ∈
      finPart (M.So B.ψ B.τ₁) := by sorry
