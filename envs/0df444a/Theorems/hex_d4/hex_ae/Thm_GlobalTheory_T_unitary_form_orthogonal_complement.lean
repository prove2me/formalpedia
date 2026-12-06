-- Prove2me | Theorems.hex_d4.hex_ae.Thm_GlobalTheory_T_unitary_form_orthogonal_complement
-- name    : GlobalTheory.T.unitary_form_orthogonal_complement
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:39:12.49227+00:00
-- url     : https://prove2.me/theorems/d4ae70fc-792f-5beb-8452-9e4c57766ce8
-- title:
--   T: unitary form orthogonal complement
-- statement:
--   The T construction uses the unitary form orthogonal complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFormOrthogonalComplementStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFormOrthogonalComplementStatement.lean#L6-L9

import Mathlib
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFormOrthogonalComplement
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFormOrthogonalComplementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_form_orthogonal_complement : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), IsUnitary actW B →
    ∀ U : Submodule ℂ W, KStable actW U → KStable actW (U.orthogonalBilin B) ∧ U ⊔ U.orthogonalBilin B = ⊤ := by sorry
