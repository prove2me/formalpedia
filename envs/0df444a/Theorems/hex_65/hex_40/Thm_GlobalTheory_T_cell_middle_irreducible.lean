-- Prove2me | Theorems.hex_65.hex_40.Thm_GlobalTheory_T_cell_middle_irreducible
-- name    : GlobalTheory.T.cell_middle_irreducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:51.049061+00:00
-- url     : https://prove2.me/theorems/65401fd5-0389-5569-a24a-b2aa8de39cb7
-- title:
--   T: cell middle irreducible
-- statement:
--   The T construction uses the cell middle irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMiddleIrreducibleStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMiddleIrreducibleStatement.lean#L10-L15

import Mathlib
import Definitions.hex_54.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMiddleIrreducible
import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMiddleIrreducibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cell_middle_irreducible : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.ThK.KP → ∀ (a a' m : ℕ) (α₀ β₀ : kˣ →* ℂˣ), IsSmoothChar α₀ → IsSmoothChar β₀ →
    (∀ x, ‖((α₀ x : ℂˣ) : ℂ)‖ = 1) → (∀ x, ‖((β₀ x : ℂˣ) : ℂ)‖ = 1) →
    ∀ b : SizeMatrix (Two (Fin a) (Fin a')) (fun j : Fin 3 => Fin (blk3 m j)), b.1 false 0 = b.1 false 2 →
      (cellMid k α₀ β₀ b.1).IsIrreducible := by sorry
