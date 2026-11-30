-- Prove2me | Theorems.hex_71.hex_18.Thm_RootFieldNumerics_degFl_symmetry_invariance
-- name    : RootFieldNumerics.degFl_symmetry_invariance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:58:57.076123+00:00
-- url     : https://prove2.me/theorems/71182d0c-d5fe-518f-88ff-e55193912c21
-- title:
--   Root Field Numerics: deg Fl symmetry invariance
-- statement:
--   The Root Field Numerics construction uses the deg Fl symmetry invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DegFlSymmetryInvariance.lean#L40-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DegFlSymmetryInvariance.lean#L40-L105

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_85.hex_30.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlSymmetryInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics

theorem RootFieldNumerics.degFl_symmetry_invariance : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ), (∀ (τ : Ψ) (a b : Fin N) (F : RP Ψ N), a ≠ b → degFl (rename (fun x : Ψ × Fin N => if x.1 = τ then (x.1, Equiv.swap a b x.2) else x) F) = -degFl F) ∧ ∀ (σ : Equiv.Perm Ψ) (F : RP Ψ N), degFl (rename (fun x : Ψ × Fin N => (σ x.1, x.2)) F) = degFl F ∧ ∀ (j : ℕ) (τ : Ψ), Sh j (σ τ) (rename (fun x : Ψ × Fin N => (σ x.1, x.2)) F) = Sh j τ F ∧ Tot (σ τ) (rename (fun x : Ψ × Fin N => (σ x.1, x.2)) F) = Tot τ F := by sorry
