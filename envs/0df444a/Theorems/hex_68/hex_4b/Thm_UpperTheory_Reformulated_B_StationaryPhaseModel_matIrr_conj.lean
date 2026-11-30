-- Prove2me | Theorems.hex_68.hex_4b.Thm_UpperTheory_Reformulated_B_StationaryPhaseModel_matIrr_conj
-- name    : UpperTheory.Reformulated.B.StationaryPhaseModel.matIrr_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:56.666541+00:00
-- url     : https://prove2.me/theorems/684b98b7-505d-5f2e-9ad2-8d84895fb690
-- title:
--   Stationary Phase Model: mat Irr conj
-- statement:
--   The Stationary Phase Model construction uses the mat Irr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StationaryPhaseModel.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StationaryPhaseModel.lean#L5-L13

import Mathlib
import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_29.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerMore
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StationaryPhaseModel
import Theorems.hex_64.hex_13.Thm_UpperTheory_Reformulated_B_G5_matIrr_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.StationaryPhaseModel.matIrr_conj :
    ∀ {Γ k : Type} [inst : Group Γ] [inst_1 : Field k] {n : ℕ} {U : Subgroup Γ} {a a' : Γ → Matrix (Fin n) (Fin n) k},
      UpperTheory.V.U3.MatIrr U a →
        ∀ (h : GL (Fin n) k),
          (∀ g ∈ U, a' g = (↑h : Matrix (Fin n) (Fin n) k) * a g * (↑h⁻¹ : Matrix (Fin n) (Fin n) k)) →
            UpperTheory.V.U3.MatIrr U a' := by sorry
