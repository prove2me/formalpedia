-- Prove2me | Theorems.hex_b3.hex_d5.Thm_GroundTheory_Automorphic_harishChandra_regularity_GL_complex
-- name    : GroundTheory.Automorphic.harishChandra_regularity_GL_complex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:47.679667+00:00
-- url     : https://prove2.me/theorems/b3d5849f-de14-49f6-89f0-48ed4bd61654
-- title:
--   Automorphic: harish Chandra regularity GL complex
-- statement:
--   The Automorphic construction uses the harish Chandra regularity GL complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L414-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L414-L428

import Mathlib
import Definitions.hex_b9.hex_31.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ContDiffCompCoordEquiv
import Definitions.hex_30.hex_91.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpChart
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Theorems.hex_0a.hex_af.Thm_GroundTheory_Automorphic_isExpLieAlgebra_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Sobolev Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open Matrix
open scoped Matrix.Norms.L2Operator

theorem GroundTheory.Automorphic.harishChandra_regularity_GL_complex (n : ℕ)
    [MeasurableSpace (⊤ : Subgroup (GL (Fin n) ℂ))] [BorelSpace (⊤ : Subgroup (GL (Fin n) ℂ))]
    (μ : Measure (⊤ : Subgroup (GL (Fin n) ℂ))) [μ.IsHaarMeasure]
    {f : (⊤ : Subgroup (GL (Fin n) ℂ)) → ℂ}
    (hf : (isExpLieAlgebra_top (𝔸 := Matrix (Fin n) (Fin n) ℂ)).IsSmoothFun f)
    (hK : IsExpLieAlgebra.IsRightKFinite (maxCompact ⊤) f)
    (hZ : (isExpLieAlgebra_top (𝔸 := Matrix (Fin n) (Fin n) ℂ)).IsZFinite ⟨f, hf⟩) :
    (∀ g, AnalyticAt ℝ
      (fun Y => f (g * (isExpLieAlgebra_top (𝔸 := Matrix (Fin n) (Fin n) ℂ)).expG Y)) 0) ∧
    ∀ U ∈ 𝓝 (1 : (⊤ : Subgroup (GL (Fin n) ℂ))), ∃ α : (⊤ : Subgroup (GL (Fin n) ℂ)) → ℂ,
      (letI := (isExpLieAlgebra_top (𝔸 := Matrix (Fin n) (Fin n) ℂ)).chartedSpace;
        ContMDiff 𝓘(ℝ, (⊤ : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))) 𝓘(ℝ, ℂ) ∞ α) ∧
      HasCompactSupport α ∧ tsupport α ⊆ U ∧ ∀ g, f g = ∫ y, f (g * y⁻¹) * α y ∂μ := by sorry
