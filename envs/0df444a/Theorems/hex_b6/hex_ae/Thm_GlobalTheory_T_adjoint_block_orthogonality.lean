-- Prove2me | Theorems.hex_b6.hex_ae.Thm_GlobalTheory_T_adjoint_block_orthogonality
-- name    : GlobalTheory.T.adjoint_block_orthogonality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:26:07.475808+00:00
-- url     : https://prove2.me/theorems/b6aef514-654d-5e64-ac5a-4242f2a8ba4d
-- title:
--   T: adjoint block orthogonality
-- statement:
--   The T construction uses the adjoint block orthogonality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonalityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonalityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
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

theorem GlobalTheory.T.adjoint_block_orthogonality : ∀ (R S : ℕ) (z w : NC R S), ∑ a : Ix R S, ∑ b : Ix R S, (if sameBlock a b then ∑ y : NC R S, (starRingEnd ℂ) (adP (Eab b a) y z) * adP (Eab b a) y w else 0) = if z = w then ((R + S : ℕ) : ℂ) else 0 := by sorry
