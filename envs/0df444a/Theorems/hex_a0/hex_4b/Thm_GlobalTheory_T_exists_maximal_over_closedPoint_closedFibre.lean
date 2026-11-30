-- Prove2me | Theorems.hex_a0.hex_4b.Thm_GlobalTheory_T_exists_maximal_over_closedPoint_closedFibre
-- name    : GlobalTheory.T.exists_maximal_over_closedPoint_closedFibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:35.643125+00:00
-- url     : https://prove2.me/theorems/a04bef28-388a-56f9-9dfe-08912f445f57
-- title:
--   T: exists maximal over closed Point closed Fibre
-- statement:
--   The T construction uses the exists maximal over closed Point closed Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalOverClosedPointClosedFibreStatement.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalOverClosedPointClosedFibreStatement.lean#L7-L16

import Mathlib
import Definitions.hex_bd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOverClosedPointClosedFibre
import Mathlib
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_60.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOverClosedPointClosedFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_maximal_over_closedPoint_closedFibre : ∀ (T E : Type) [CommRing T] [IsLocalRing T] [CommRing E] [Algebra (Polynomial T) E]
    [Algebra.FiniteType (Polynomial T) E] (Q : Ideal E) [Q.IsPrime],
    Q.comap (algebraMap (Polynomial T) E) =
      (IsLocalRing.maximalIdeal T).map (Polynomial.C : T →+* Polynomial T) →
    ∃ y : Ideal E, y.IsMaximal ∧ Q ≤ y ∧
      y.comap (algebraMap (Polynomial T) E) ≠
        (IsLocalRing.maximalIdeal T).map (Polynomial.C : T →+* Polynomial T) ∧
      (y.comap (algebraMap (Polynomial T) E)).comap (Polynomial.C : T →+* Polynomial T) =
        IsLocalRing.maximalIdeal T := by sorry
