-- Prove2me | Theorems.hex_71.hex_a6.Thm_Formalism_L2_Th1_D_TraceNormBounds_poly_id
-- name    : Formalism.L2.Th1.D.TraceNormBounds.poly_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T21:45:02.807131+00:00
-- url     : https://prove2.me/theorems/71a63068-5b1b-45e6-b972-6aec0cad7c56
-- title:
--   Trace Norm Bounds: poly id
-- statement:
--   The Trace Norm Bounds construction uses the poly id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/NormLeInvOfLtOne.lean#L15-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/NormLeInvOfLtOne.lean#L15-L56

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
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
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog frobVar)
open Formalism.L2.Th1.D.TraceNormBounds

theorem Formalism.L2.Th1.D.TraceNormBounds.poly_id (l : ℕ) (hl : l.Prime) : ∃ Q : Polynomial ℤ,
    (Polynomial.X ^ l - Polynomial.X - ∏ n ∈ Finset.range l,
      (Polynomial.X - ((n : ℕ) : Polynomial ℤ)) : Polynomial ℤ) = Polynomial.C (l : ℤ) * Q := by sorry
