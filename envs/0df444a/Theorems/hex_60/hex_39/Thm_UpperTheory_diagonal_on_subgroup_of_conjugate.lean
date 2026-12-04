-- Prove2me | Theorems.hex_60.hex_39.Thm_UpperTheory_diagonal_on_subgroup_of_conjugate
-- name    : UpperTheory.diagonal_on_subgroup_of_conjugate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:51:19.347486+00:00
-- url     : https://prove2.me/theorems/60392ff3-0671-5129-989a-ba878ba71263
-- title:
--   Upper Theory: diagonal on subgroup of conjugate
-- statement:
--   The Upper Theory construction uses the diagonal on subgroup of conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/DiagonalOnSubgroupOfConjugate.lean#L30-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/DiagonalOnSubgroupOfConjugate.lean#L30-L96

import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_2c.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DiagonalOnSubgroupOfConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V

theorem UpperTheory.diagonal_on_subgroup_of_conjugate :
    ∀ {Γ k : Type} [Group Γ] [Field k] (H : Subgroup Γ) (W : Γ →* GL (Fin 2) k) (Ψ : Γ →* kˣ) (M : GL (Fin 3) k), (∀ g ∈ H, (M : Matrix (Fin 3) (Fin 3) k) * !![W g 0 0, 0, W g 0 1; 0, 1, 0; W g 1 0, 0, W g 1 1] = Matrix.diagonal ![(Ψ g : k), 1, (((Ψ g)⁻¹ : kˣ) : k)] * (M : Matrix (Fin 3) (Fin 3) k)) → Af.IsDiagOn W H ![Ψ, Ψ⁻¹] := by sorry
