-- Prove2me | Theorems.hex_c0.hex_30.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_eq_conv_of_aeval_laplacian_eq_zero
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.exists_eq_conv_of_aeval_laplacian_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:45:50.13553+00:00
-- url     : https://prove2.me/theorems/c0306c31-b3e0-4904-9a8e-2082de86c4f2
-- title:
--   Is Exp Lie Algebra: exists eq conv of aeval laplacian eq zero
-- statement:
--   The Is Exp Lie Algebra construction uses the exists eq conv of aeval laplacian eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L279-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L279-L355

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
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.exists_eq_conv_of_aeval_laplacian_eq_zero [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {ι : Type*} [Fintype ι]
    (bL : Module.Basis ι ℝ h.lieSubalgebra) (P : Polynomial ℂ) (hP : P.Monic) (hPd : 0 < P.natDegree)
    (f : h.smoothFuns (F := ℂ)) (hf : Polynomial.aeval (h.laplacian bL) P f = 0)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ α : G → ℂ, (letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ α) ∧ HasCompactSupport α ∧
      tsupport α ⊆ U ∧ ∀ g : G, (f : G → ℂ) g = ∫ y, (f : G → ℂ) (g * y⁻¹) * α y ∂μ := by sorry
