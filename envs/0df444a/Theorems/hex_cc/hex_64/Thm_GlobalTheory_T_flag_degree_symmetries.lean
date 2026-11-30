-- Prove2me | Theorems.hex_cc.hex_64.Thm_GlobalTheory_T_flag_degree_symmetries
-- name    : GlobalTheory.T.flag_degree_symmetries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:34:50.033522+00:00
-- url     : https://prove2.me/theorems/cc648158-0d76-598e-91dd-fa3793d897e8
-- title:
--   T: flag degree symmetries
-- statement:
--   The T construction uses the flag degree symmetries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagDegreeSymmetriesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagDegreeSymmetriesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1c.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeSymmetries
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_04.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeSymmetriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_degree_symmetries : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ), (∀ (τ : Ψ) (a b : Fin N) (F : RP Ψ N), a ≠ b → degFl (rename (fun x : Ψ × Fin N => if x.1 = τ then (x.1, Equiv.swap a b x.2) else x) F) = -degFl F) ∧ ∀ (σ : Equiv.Perm Ψ) (F : RP Ψ N), degFl (rename (fun x : Ψ × Fin N => (σ x.1, x.2)) F) = degFl F ∧ ∀ (j : ℕ) (τ : Ψ), Sh j (σ τ) (rename (fun x : Ψ × Fin N => (σ x.1, x.2)) F) = Sh j τ F ∧ Tot (σ τ) (rename (fun x : Ψ × Fin N => (σ x.1, x.2)) F) = Tot τ F := by sorry
