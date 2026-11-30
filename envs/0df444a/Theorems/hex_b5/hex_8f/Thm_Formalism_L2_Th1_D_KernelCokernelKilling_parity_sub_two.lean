-- Prove2me | Theorems.hex_b5.hex_8f.Thm_Formalism_L2_Th1_D_KernelCokernelKilling_parity_sub_two
-- name    : Formalism.L2.Th1.D.KernelCokernelKilling.parity_sub_two
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:24:33.088813+00:00
-- url     : https://prove2.me/theorems/b58f495c-6281-490b-b403-185cb96f1b88
-- title:
--   Kernel Cokernel Killing: parity sub two
-- statement:
--   The Kernel Cokernel Killing construction uses the parity sub two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/EqZeroOfPowEqOne.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/EqZeroOfPowEqOne.lean#L185-L190

import Definitions.hex_4d.hex_a2.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_LetterShift
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_56.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_EqZeroOfPowEqOne
import Theorems.hex_b2.hex_d3.Thm_Formalism_InvariantFactorPaths_G7_frobVar_eq_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral letterLog entLog)
open Formalism.InvariantFactorPaths.G7 (frobVar frobVar_eq_expand UnrOK)
open Formalism.L2.Th1.D.KernelCokernelKilling
open MvPowerSeries
variable {K : Type} [NormedField K] {τ : Type}

theorem Formalism.L2.Th1.D.KernelCokernelKilling.parity_sub_two {d : ℕ} [NeZero d] (hd : Even d) (t : ZMod d) :
    (t - 2).val % 2 = t.val % 2 := by sorry
