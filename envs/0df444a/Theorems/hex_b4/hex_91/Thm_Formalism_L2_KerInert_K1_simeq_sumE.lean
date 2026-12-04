-- Prove2me | Theorems.hex_b4.hex_91.Thm_Formalism_L2_KerInert_K1_simeq_sumE
-- name    : Formalism.L2.KerInert.K1.simeq_sumE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:42:00.935015+00:00
-- url     : https://prove2.me/theorems/b4914c81-fea4-5b4a-aa6e-983d0d3f0b8f
-- title:
--   K1: simeq sum E
-- statement:
--   The K1 construction uses the simeq sum E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L381-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L381-L387

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF cob UnrOK IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC)
variable {l : ℕ} [Fact l.Prime]
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l

theorem Formalism.L2.KerInert.K1.simeq_sumE {ιr : Type} [Fintype ιr] {T Cb : MvPowerSeries (Fin 2) ℂ_[l]} (h : Formalism.InvariantFactorPaths.G7.Simeq T Cb) :
    Formalism.InvariantFactorPaths.G7.Simeq (Formalism.L2.Th1.D.sumE (ι := ιr) (N0 := 1) (N1 := 1) T)
      (Formalism.L2.Th1.D.sumE (ι := ιr) (N0 := 1) (N1 := 1) Cb) := by sorry
