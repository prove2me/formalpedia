-- Prove2me | Theorems.hex_d2.hex_23.Thm_Formalism_L2_Th1_D_ip_integral_add
-- name    : Formalism.L2.Th1.D.ip_integral_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:00:51.456447+00:00
-- url     : https://prove2.me/theorems/d22346fe-4ab6-45c8-ba19-1a1f88d68f79
-- title:
--   D: ip integral add
-- statement:
--   The D construction uses the ip integral add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/IpNormPowSubPowLe.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/IpNormPowSubPowLe.lean#L47-L50

import Definitions.hex_4d.hex_a2.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_LetterShift
import Definitions.hex_86.hex_9b.Def_Formalism_FormalGroupWitt_WeightInvariance
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_ec.hex_7c.Def_Lemmata_GeneralBFactUpper_Imports
import Definitions.hex_0f.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IpNormPowSubPowLe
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
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF UnrOK frobVar frobVar_eq_expand)
variable {K : Type} [NormedField K] {τ : Type}

theorem Formalism.L2.Th1.D.ip_integral_add [IsUltrametricDist K] {f g : MvPowerSeries τ K} (hf : Integral f)
    (hg : Integral g) : Integral (f + g) := by sorry
