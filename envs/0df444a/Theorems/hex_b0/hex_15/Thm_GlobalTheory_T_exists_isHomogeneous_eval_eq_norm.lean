-- Prove2me | Theorems.hex_b0.hex_15.Thm_GlobalTheory_T_exists_isHomogeneous_eval_eq_norm
-- name    : GlobalTheory.T.exists_isHomogeneous_eval_eq_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:56.801314+00:00
-- url     : https://prove2.me/theorems/b0151b1d-a908-51d8-8332-fffc2a2636a4
-- title:
--   T: exists is Homogeneous eval eq norm
-- statement:
--   The T construction uses the exists is Homogeneous eval eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCompHomogeneousIsHomogeneousStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCompHomogeneousIsHomogeneousStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompHomogeneousIsHomogeneous
import Mathlib
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompHomogeneousIsHomogeneousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isHomogeneous_eval_eq_norm : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (n d : ℕ) (f : MvPolynomial (Fin n) L), f.IsHomogeneous d → ∃ F : MvPolynomial (Fin n × Fin (Module.finrank K L)) K, F.IsHomogeneous (d * Module.finrank K L) ∧ ∀ y : Fin n × Fin (Module.finrank K L) → K, MvPolynomial.eval y F = Algebra.norm K (MvPolynomial.eval (fun i => ∑ j, algebraMap K L (y (i, j)) * Module.finBasis K L j) f) := by sorry
