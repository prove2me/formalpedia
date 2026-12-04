-- Prove2me | Theorems.hex_59.hex_2f.Thm_Formalism_L2_KerInert_K1_subst_log_sgn
-- name    : Formalism.L2.KerInert.K1.subst_log_sgn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:42:37.625214+00:00
-- url     : https://prove2.me/theorems/592f22dc-7f04-56ba-b346-5381fd4ac42f
-- title:
--   K1: subst log sgn
-- statement:
--   The K1 construction uses the subst log sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L523-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConstantCoeffFormalSum.lean#L523-L538

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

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
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.K1.subst_log_sgn (hp : p ≠ 2) {τ : Type} (k : τ) (e : ℤ) (he : e = 1 ∨ e = -1) :
    PowerSeries.subst (MvPowerSeries.C (e : K0 p) * MvPowerSeries.X k : MvPowerSeries τ (K0 p)) (logF p) =
      MvPowerSeries.C (e : K0 p) * PowerSeries.subst (MvPowerSeries.X k : MvPowerSeries τ (K0 p)) (logF p) := by sorry
