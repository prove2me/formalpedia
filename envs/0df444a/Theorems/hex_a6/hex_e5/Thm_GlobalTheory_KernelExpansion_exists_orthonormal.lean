-- Prove2me | Theorems.hex_a6.hex_e5.Thm_GlobalTheory_KernelExpansion_exists_orthonormal
-- name    : GlobalTheory.KernelExpansion.exists_orthonormal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:18:25.228429+00:00
-- url     : https://prove2.me/theorems/a6e51736-721d-553d-91dd-1ab2be790203
-- title:
--   Kernel Expansion: exists orthonormal
-- statement:
--   The Kernel Expansion construction uses the exists orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrablePh.lean#L29-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrablePh.lean#L29-L58

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
import Definitions.hex_61.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProofStatement
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergencePropertiesStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientIntegrableMajorantStatement
import Definitions.hex_e1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsContRepKernelIntegralCompactSupportStatement
import Definitions.hex_73.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DenseCompactlySupportedL2Statement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeFnSumSmulAeEq
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.KernelExpansion

theorem GlobalTheory.KernelExpansion.exists_orthonormal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))]
    (hT : IsOrthProjOnto T (LinearMap.range (T : H →ₗ[ℂ] H))) (D : ℕ)
    (hD : Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) = D) :
    ∃ y : Fin D → H, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = LinearMap.range (T : H →ₗ[ℂ] H) ∧
      (∀ i, T (y i) = y i) ∧ ∀ g, T g = ∑ i, ⟪y i, g⟫_ℂ • y i := by sorry
