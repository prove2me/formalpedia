-- Prove2me | Theorems.hex_c9.hex_1c.Thm_GlobalTheory_ThetaUnifWeight_exists_decomp_linear
-- name    : GlobalTheory.ThetaUnifWeight.exists_decomp_linear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:04.407548+00:00
-- url     : https://prove2.me/theorems/c91cbed2-81e5-5fbe-a78c-3fb443487b67
-- title:
--   Theta Unif Weight: exists decomp linear
-- statement:
--   The Theta Unif Weight construction uses the exists decomp linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyBoundedUniformly.lean#L27-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyBoundedUniformly.lean#L27-L61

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
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaUnifWeight.exists_decomp_linear {T : Type} (Ψ : T → (κ → AF F) → ℂ) (hΨ : ∀ t, Ψ t ∈ schA F κ)
    (hb : ∀ l ∈ (adeleClass F).adm κ, ∃ C : ℝ, ∀ t, ‖l (Ψ t)‖ ≤ C) (S : Submodule ℂ ((κ → Af F) → ℂ))
    (hS : ∀ t (y : κ → mixedEmbedding.mixedSpace F),
      (fun z : κ → Af F => Ψ t fun i => mk ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (y i)) (z i)) ∈ S) :
    ∃ (m : ℕ) (g : Fin m → (κ → Af F) → ℂ) (A : Fin m → ((κ → AF F) → ℂ) →ₗ[ℂ] SInf F κ), (∀ j, g j ∈ S) ∧
      (∀ t, Ψ t = ∑ j, pureA F (A j (Ψ t)) (g j)) ∧
      ∀ j (l : SInf F κ →L[ℂ] ℂ), l.toLinearMap ∘ₗ A j ∈ (adeleClass F).adm κ := by sorry
