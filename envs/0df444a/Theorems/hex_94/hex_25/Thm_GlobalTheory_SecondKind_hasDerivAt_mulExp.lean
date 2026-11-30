-- Prove2me | Theorems.hex_94.hex_25.Thm_GlobalTheory_SecondKind_hasDerivAt_mulExp
-- name    : GlobalTheory.SecondKind.hasDerivAt_mulExp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:12.443264+00:00
-- url     : https://prove2.me/theorems/942594d1-3b63-5935-8b95-a46c5c5bd70b
-- title:
--   Second Kind: has Deriv At mul Exp
-- statement:
--   The Second Kind construction uses the has Deriv At mul Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnInvSetOfSmoothAlongProdExp.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnInvSetOfSmoothAlongProdExp.lean#L59-L68

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_07.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnInvSetOfSmoothAlongProdExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped ContDiff
open GlobalTheory GlobalTheory.SecondKind
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] {d : ℕ}

theorem GlobalTheory.SecondKind.hasDerivAt_mulExp (y : Lie E d) (Z : Matrix (Fin d) (Fin d) (Cinf E)) :
    HasDerivAt (fun s : ℝ => toL (Matrix.of y * NormedSpace.exp (s • Z))) (toL (Matrix.of y * Z)) 0 := by sorry
