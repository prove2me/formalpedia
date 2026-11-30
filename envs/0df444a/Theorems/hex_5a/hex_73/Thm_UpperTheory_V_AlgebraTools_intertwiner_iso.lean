-- Prove2me | Theorems.hex_5a.hex_73.Thm_UpperTheory_V_AlgebraTools_intertwiner_iso
-- name    : UpperTheory.V.AlgebraTools.intertwiner_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:24.689701+00:00
-- url     : https://prove2.me/theorems/5a7380bc-5c16-4c99-86dd-aa9a6020ca48
-- title:
--   Algebra Tools: intertwiner iso
-- statement:
--   The Algebra Tools construction uses the intertwiner iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IntertwinerIso.lean#L5-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IntertwinerIso.lean#L5-L95

import Mathlib
import Definitions.hex_f2.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IntertwinerIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.intertwiner_iso :
    ∀ {F Γ : Type} [Field F] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (ρ : Γ → Matrix m m F) (ρ' : Γ → Matrix n n F), Submodule.span F (Set.range ρ) = ⊤ → Submodule.span F (Set.range ρ') = ⊤ → (∀ V : Matrix m n F, (∀ g, ρ g * V = V * ρ' g) → V ≠ 0 → ∃ V' : Matrix n m F, V * V' = 1 ∧ V' * V = 1) ∧ ∀ V : Matrix m m F, (∀ g, ρ g * V = V * ρ g) → ∃ c : F, V = c • (1 : Matrix m m F) := by sorry
