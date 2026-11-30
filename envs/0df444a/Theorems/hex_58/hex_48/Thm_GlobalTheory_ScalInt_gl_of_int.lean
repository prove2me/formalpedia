-- Prove2me | Theorems.hex_58.hex_48.Thm_GlobalTheory_ScalInt_gl_of_int
-- name    : GlobalTheory.ScalInt.gl_of_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:17.799354+00:00
-- url     : https://prove2.me/theorems/584892f1-4177-53e7-9643-47e718996c4b
-- title:
--   Scal Int: gl of int
-- statement:
--   The Scal Int construction uses the gl of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L46-L58

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.ScalInt

theorem GlobalTheory.ScalInt.gl_of_int {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (m : GL (Fin n) K)
    (h1 : ∀ i j, (m : Matrix (Fin n) (Fin n) K) i j ∈ O)
    (h2 : ∀ i j, ((m⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j ∈ O) :
    ∃ x : GL (Fin n) O, bc O.subtype x = m := by sorry
