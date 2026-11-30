-- Prove2me | Theorems.hex_a4.hex_1d.Thm_Formalism_L2_Th1_D_InverseCommuting_sum_even
-- name    : Formalism.L2.Th1.D.InverseCommuting.sum_even
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T10:37:18.872653+00:00
-- url     : https://prove2.me/theorems/a41ddd1d-3fa0-491f-a0f9-a4c16f3453cc
-- title:
--   Inverse Commuting: sum even
-- statement:
--   The Inverse Commuting construction uses the sum even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/TilInvariantLOf.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/TilInvariantLOf.lean#L38-L42

import Definitions.hex_ab.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionPointsIntegral
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_56.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_EqZeroOfPowEqOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_59.hex_07.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_TilInvariantLOf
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
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog)
open MvPowerSeries
open Formalism.L2.Th1.D.InverseCommuting
variable {d : ℕ} [NeZero d]

theorem Formalism.L2.Th1.D.InverseCommuting.sum_even {M : Type} [AddCommMonoid M] (f : ZMod d → M) :
    (∑ s : ZMod d, if s.val % 2 = 0 then f s else 0) =
      ∑ s : {s : ZMod d // s.val % 2 = 0}, f s.1 := by sorry
