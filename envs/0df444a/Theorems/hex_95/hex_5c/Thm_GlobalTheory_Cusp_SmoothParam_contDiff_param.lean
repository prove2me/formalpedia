-- Prove2me | Theorems.hex_95.hex_5c.Thm_GlobalTheory_Cusp_SmoothParam_contDiff_param
-- name    : GlobalTheory.Cusp.SmoothParam.contDiff_param
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T21:06:41.413204+00:00
-- url     : https://prove2.me/theorems/955c9e32-ceea-53dd-84fb-f04d32fa23ed
-- title:
--   Smooth Param: cont Diff param
-- statement:
--   The Smooth Param construction uses the cont Diff param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffConstantTermCocompactSmoothParameterFami.lean#L93-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffConstantTermCocompactSmoothParameterFami.lean#L93-L120

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFami
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.SmoothParam
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]

theorem GlobalTheory.Cusp.SmoothParam.contDiff_param (hc : Cocompact Γ N) (g : G) {k : ℕ} (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : G → (Fin k → ℝ) → E),
      (∀ γ ∈ Γ, ∀ x t, H (γ * x) t = H x t) → (∀ x, ContDiff ℝ ∞ (H x)) →
      (∀ m : ℕ, Continuous fun p : G × (Fin k → ℝ) => iteratedFDeriv ℝ m (H p.1) p.2) →
      ContDiff ℝ n fun t => ∫ q, H ((q.out : N) * g) t ∂probMeasure Γ N := by sorry
