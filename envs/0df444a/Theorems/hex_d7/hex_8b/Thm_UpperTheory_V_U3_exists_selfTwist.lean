-- Prove2me | Theorems.hex_d7.hex_8b.Thm_UpperTheory_V_U3_exists_selfTwist
-- name    : UpperTheory.V.U3.exists_selfTwist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:39.641181+00:00
-- url     : https://prove2.me/theorems/d78b7414-eb0b-48b9-a427-957c6cbd7fbc
-- title:
--   U3: exists self Twist
-- statement:
--   The U3 construction uses the exists self Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/Clifford.lean#L166-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/Clifford.lean#L166-L237

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_27.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Clifford
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.exists_selfTwist :
    ∀ {Γ κ : Type} [Group Γ] [Field κ] [IsAlgClosed κ] [CharZero κ] {m : ℕ} (ρ : Γ →* GL (Fin m) κ) (H : Subgroup Γ) [H.Normal],
      (∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ H) → MatIrr ⊤ (fun g => (ρ g : Matrix (Fin m) (Fin m) κ)) → ¬ MatIrr H (fun g => (ρ g : Matrix (Fin m) (Fin m) κ)) →
      ∃ φ : Γ →* κˣ, φ ≠ 1 ∧ H ≤ φ.ker ∧ φ ^ m = 1 ∧
        MatIso ⊤ (fun g => ((φ g : κˣ) : κ) • (ρ g : Matrix (Fin m) (Fin m) κ)) (fun g => (ρ g : Matrix (Fin m) (Fin m) κ)) := by sorry
