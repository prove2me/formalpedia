-- Prove2me | Theorems.hex_b2.hex_cc.Thm_GlobalTheory_T_finiteDimensional_modularForm_cuspForm_of_gamma_le
-- name    : GlobalTheory.T.finiteDimensional_modularForm_cuspForm_of_gamma_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:41.485036+00:00
-- url     : https://prove2.me/theorems/b2cc98f5-48b2-5acb-9682-6f1129d20e45
-- title:
--   T: finite Dimensional modular Form cusp Form of gamma le
-- statement:
--   The T construction uses the finite Dimensional modular Form cusp Form of gamma le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalOfGammaLeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalOfGammaLeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalOfGammaLe
import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalOfGammaLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_modularForm_cuspForm_of_gamma_le : ∀ (M : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℤ), 0 < M → CongruenceSubgroup.Gamma M ≤ Γ → FiniteDimensional ℂ (ModularForm Γ k) ∧ FiniteDimensional ℂ (CuspForm Γ k) := by sorry
