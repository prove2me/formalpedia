-- Prove2me | Theorems.hex_9e.hex_54.Thm_GlobalTheory_ArtinSpan_exists_monic
-- name    : GlobalTheory.ArtinSpan.exists_monic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:31:22.474844+00:00
-- url     : https://prove2.me/theorems/9e54f2c0-15c7-45a1-b698-303e8aba4ee2
-- title:
--   Artin Span: exists monic
-- statement:
--   The Artin Span construction uses the exists monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialReductionModElementary.lean#L18-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialReductionModElementary.lean#L18-L56

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSpan
open Polynomial
variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] {N : ℕ}

theorem GlobalTheory.ArtinSpan.exists_monic (x : Fin N → Q) (hx : ∏ l, (X - C (x l)) = (X : Q[X]) ^ N) (j : Fin N) :
    ∃ g : (Algebra.adjoin R (x '' {l | (j : ℕ) + 1 ≤ (l : ℕ)}))[X],
      g.Monic ∧ g.natDegree ≤ (j : ℕ) + 1 ∧ aeval (x j) g = 0 := by sorry
