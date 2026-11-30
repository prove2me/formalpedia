-- Prove2me | Theorems.hex_49.hex_9f.Thm_Formalism_L2_Th1_C_hasSubst_of_cc
-- name    : Formalism.L2.Th1.C.hasSubst_of_cc
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:03:21.549428+00:00
-- url     : https://prove2.me/theorems/499f8897-3803-4dc1-aee2-f5fa65027dc6
-- title:
--   C: has Subst of cc
-- statement:
--   The C construction uses the has Subst of cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/SecondCoefficientNorms/BinomialSeriesCoefficients/CoeffPowEqZeroOfCc.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/SecondCoefficientNorms/BinomialSeriesCoefficients/CoeffPowEqZeroOfCc.lean#L11-L12

import Definitions.hex_0d.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_IntBinomScalar
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
variable {K : Type} [Field K] [CharZero K] {σ : Type}

theorem Formalism.L2.Th1.C.hasSubst_of_cc {f : MvPowerSeries σ K} (hf : MvPowerSeries.constantCoeff f = 0) :
    PowerSeries.HasSubst f := by sorry
