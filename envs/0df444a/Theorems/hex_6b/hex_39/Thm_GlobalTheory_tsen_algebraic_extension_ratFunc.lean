-- Prove2me | Theorems.hex_6b.hex_39.Thm_GlobalTheory_tsen_algebraic_extension_ratFunc
-- name    : GlobalTheory.tsen_algebraic_extension_ratFunc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:57.808048+00:00
-- url     : https://prove2.me/theorems/6b398fdd-889b-5afe-bef7-1825ac8c54c1
-- title:
--   Global Theory: tsen algebraic extension rat Func
-- statement:
--   The Global Theory construction uses the tsen algebraic extension rat Func property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsenAlgebraicExtensionRatFunc.lean#L297-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsenAlgebraicExtensionRatFunc.lean#L297-L303

import Mathlib
import Definitions.hex_35.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COnePropertyFiniteExtensionStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsenAlgebraicExtensionRatFunc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open Polynomial

theorem GlobalTheory.tsen_algebraic_extension_ratFunc :
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (RatFunc k) K]
      [Algebra.IsAlgebraic (RatFunc k) K] (n d : ℕ) (f : MvPolynomial (Fin n) K),
      f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by sorry
