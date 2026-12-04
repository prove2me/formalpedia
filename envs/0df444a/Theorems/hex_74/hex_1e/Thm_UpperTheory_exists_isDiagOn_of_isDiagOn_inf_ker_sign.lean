-- Prove2me | Theorems.hex_74.hex_1e.Thm_UpperTheory_exists_isDiagOn_of_isDiagOn_inf_ker_sign
-- name    : UpperTheory.exists_isDiagOn_of_isDiagOn_inf_ker_sign
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:51:41.008848+00:00
-- url     : https://prove2.me/theorems/741e5095-ea4d-5de3-bfd3-94b699987193
-- title:
--   Upper Theory: exists is Diag On of is Diag On inf ker sign
-- statement:
--   The Upper Theory construction uses the exists is Diag On of is Diag On inf ker sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsIsDiagOnOfIsDiagOnInfKerSign.lean#L109-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsIsDiagOnOfIsDiagOnInfKerSign.lean#L109-L226

import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_dd.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsIsDiagOnOfIsDiagOnInfKerSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V

theorem UpperTheory.exists_isDiagOn_of_isDiagOn_inf_ker_sign :
    ∀ {Γ k : Type} [Group Γ] [Field k] [CharZero k] (H : Subgroup Γ) (η : Γ →* ℤˣ) (W : Γ →* GL (Fin 2) k) (Ψ : Γ →* kˣ), Af.IsDiagOn W (H ⊓ η.ker) ![Ψ, Ψ⁻¹] → ∃ χ : Fin 2 → Γ →* kˣ, (∀ i g, Ψ g = 1 → η g = 1 → χ i g = 1) ∧ Af.IsDiagOn W H χ := by sorry
