-- Prove2me | Theorems.hex_65.hex_f5.Thm_GlobalTheory_KummerDiv_divisor_step
-- name    : GlobalTheory.KummerDiv.divisor_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:51:26.838138+00:00
-- url     : https://prove2.me/theorems/65f5c845-9b57-550a-abcc-f0c3d665b464
-- title:
--   Kummer Div: divisor step
-- statement:
--   The Kummer Div construction uses the divisor step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAffineCurveDivisorUnitDecomposition.lean#L170-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAffineCurveDivisorUnitDecomposition.lean#L170-L211

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_fe.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupDedekindAlgClosedDivisibleStatement
import Definitions.hex_38.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinitzPiIdealsLinearEquivOfClassGroupProd
import Definitions.hex_18.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAffineCurveDivisorUnitDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.KummerDiv

theorem GlobalTheory.KummerDiv.divisor_step : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ f : B, f ≠ 0 → ∀ b : B, b ≠ 0 →
    ∀ m : ℕ, ∃ g : B, g ≠ 0 ∧ IsCoprime f g ∧ ∃ u : (Localization.Away (f * g))ˣ,
      ∃ n d t n' d' : B, IsCoprime f n ∧ IsCoprime f d ∧ IsCoprime g n' ∧ IsCoprime g d' ∧
      algebraMap B (Localization.Away (f * g)) (b * d) =
        (u : Localization.Away (f * g)) * algebraMap B (Localization.Away (f * g)) (n * f ^ m) ∧
      (u : Localization.Away (f * g)) * algebraMap B (Localization.Away (f * g)) (t ^ q * d') =
        algebraMap B (Localization.Away (f * g)) n' := by sorry
