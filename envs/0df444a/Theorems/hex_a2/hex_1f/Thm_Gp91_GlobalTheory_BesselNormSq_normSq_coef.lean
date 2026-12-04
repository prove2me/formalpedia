-- Prove2me | Theorems.hex_a2.hex_1f.Thm_Gp91_GlobalTheory_BesselNormSq_normSq_coef
-- name    : Gp91.GlobalTheory.BesselNormSq.normSq_coef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:05.596329+00:00
-- url     : https://prove2.me/theorems/a21f9132-fd7f-56af-a0be-2da1726f1e99
-- title:
--   Bessel Norm Sq: norm Sq coef
-- statement:
--   The Bessel Norm Sq construction uses the norm Sq coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselSettingUniformConstant.lean#L62-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselSettingUniformConstant.lean#L62-L110

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_4d.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFormalDegreePairingStatement
import Definitions.hex_6a.hex_ba.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFormalDegreeIdentityStatement
import Definitions.hex_75.hex_5d.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BetaInfEqIntegralOfIntegrableCoefficientImports
import Definitions.hex_a8.hex_87.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselPeriodAdjointPairStatement
import Definitions.hex_c8.hex_40.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselNormSqEqConstMulArchPairingImports
import Definitions.hex_15.hex_6a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DecayThresholdsOfSpectralGapConditionImports
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_07.hex_82.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingUniformConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.BesselNormSq
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Gp91.GlobalTheory.BesselNormSq.normSq_coef : HypsG → ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq), ∃ c : ℝ, 0 < c ∧ ∀ (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (l : R.H → Wp) (l' : R.H → Wq) (dd : ℝ), R.IsDG ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → IsBeL R D.z D.π D.μW D.μN l → IsBeL R D.z' D.π' D.μW' D.μN l' → (∀ w, w ≠ 0 → PI.BesselPeriodGGP.fdegH D.μG R.σ w = dd) → ∀ F s, IsCoef R l l' F s → B.normSq D F = ENNReal.ofReal (c * ‖s‖ ^ 2 / dd) := by sorry
