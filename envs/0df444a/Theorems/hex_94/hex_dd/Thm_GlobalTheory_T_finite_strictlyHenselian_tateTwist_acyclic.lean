-- Prove2me | Theorems.hex_94.hex_dd.Thm_GlobalTheory_T_finite_strictlyHenselian_tateTwist_acyclic
-- name    : GlobalTheory.T.finite_strictlyHenselian_tateTwist_acyclic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T00:33:10.410938+00:00
-- url     : https://prove2.me/theorems/94dd0c80-8a3c-561b-b5f3-11ea26784e83
-- title:
--   T: finite strictly Henselian tate Twist acyclic
-- statement:
--   The T construction uses the finite strictly Henselian tate Twist acyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteStrictlyHenselianTateTwistAcyclicStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteStrictlyHenselianTateTwistAcyclicStatement.lean#L8-L10

import Mathlib
import Definitions.hex_ba.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteStrictlyHenselianTateTwistAcyclic
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_15.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteStrictlyHenselianTateTwistAcyclicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_strictlyHenselian_tateTwist_acyclic : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ (T : Type) [CommRing T] [Algebra A T],
  Module.Finite A T → ∀ s i : ℤ, 0 < s → Subsingleton (Ht q (sp T) s i) := by sorry
