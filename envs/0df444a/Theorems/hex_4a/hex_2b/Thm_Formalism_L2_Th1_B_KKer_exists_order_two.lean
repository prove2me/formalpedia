-- Prove2me | Theorems.hex_4a.hex_2b.Thm_Formalism_L2_Th1_B_KKer_exists_order_two
-- name    : Formalism.L2.Th1.B.KKer.exists_order_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:58.959136+00:00
-- url     : https://prove2.me/theorems/4a2b79de-04e3-567a-bd1e-1fac0f6e0cf2
-- title:
--   KKer: exists order two
-- statement:
--   The KKer construction uses the exists order two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NotInKernelOfMultiplierTorsion.lean#L109-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NotInKernelOfMultiplierTorsion.lean#L109-L122

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KKer
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)

theorem Formalism.L2.Th1.B.KKer.exists_order_two {G : Type*} [AddCommGroup G] (Q : G) (hQ : Q ≠ 0) (a : ℕ)
    (h : 2 ^ a • Q = 0) : ∃ j : ℕ, 2 ^ j • Q ≠ 0 ∧ 2 ^ j • Q + 2 ^ j • Q = 0 := by sorry
