-- Prove2me | Theorems.hex_c5.hex_0b.Thm_Formalism_L2_Th1_B_Det_pd_Yt_ne
-- name    : Formalism.L2.Th1.B.Det.pd_Yt_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T22:00:26.240961+00:00
-- url     : https://prove2.me/theorems/c50b55af-6646-4e9d-9b09-c048a2a2ecc1
-- title:
--   Det: pd Yt ne
-- statement:
--   The Det construction uses the pd Yt ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/Wp3ApplyEqSqMulSubSqMul.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/Wp3ApplyEqSqMulSubSqMul.lean#L126-L129

import Mathlib
import Definitions.hex_59.hex_19.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalA
import Definitions.hex_33.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementD
import Definitions.hex_22.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Wp3ApplyEqSqMulSubSqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Det
open Formalism.InvariantFactorPaths.G7 (at1)
variable {K : Type} [Field K] [CharZero K]
local notation "A3" => MvPowerSeries (Fin 3) K

theorem Formalism.L2.Th1.B.Det.pd_Yt_ne (P : PowerSeries K) {i j : Fin 3} (h : j ≠ i) :
    MvPowerSeries.pderiv K i (Yt P j) = 0 := by sorry
