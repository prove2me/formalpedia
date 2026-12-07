-- Prove2me | Theorems.hex_4a.hex_98.Thm_GlobalTheory_T_exists_hermitian_form_char_poly
-- name    : GlobalTheory.T.exists_hermitian_form_char_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:12:27.87986+00:00
-- url     : https://prove2.me/theorems/4a98098d-a434-5cc4-89e9-47ec7010d131
-- title:
--   T: exists hermitian form char poly
-- statement:
--   The T construction uses the exists hermitian form char poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianFormCharPolyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianFormCharPolyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_04.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianFormCharPoly
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianFormCharPolyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter Formalism.UG GlobalTheory.BCT
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_hermitian_form_char_poly : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (P : E[X]), P ∈ Ell E n → ∃ M G : Matrix (Fin n) (Fin n) E, M.charpoly = P ∧ IsUnit G ∧ cT (IsCMField.complexConj E).toRingEquiv.toRingHom G = G ∧ cT (IsCMField.complexConj E).toRingEquiv.toRingHom M * G * M = G := by sorry
