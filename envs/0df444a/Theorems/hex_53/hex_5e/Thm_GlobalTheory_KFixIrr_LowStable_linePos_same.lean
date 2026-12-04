-- Prove2me | Theorems.hex_53.hex_5e.Thm_GlobalTheory_KFixIrr_LowStable_linePos_same
-- name    : GlobalTheory.KFixIrr.LowStable.linePos_same
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:33.347029+00:00
-- url     : https://prove2.me/theorems/535e6272-0c56-58ed-9b94-57138323ad7f
-- title:
--   Low Stable: line Pos same
-- statement:
--   The Low Stable construction uses the line Pos same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentInvariant.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentInvariant.lean#L71-L73

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Kronecker
noncomputable section
open Formalism.BasicNotions.TH MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowStable

theorem GlobalTheory.KFixIrr.LowStable.linePos_same {P Q R S : ℕ} (a : Ix P Q) (c d : Ix R S) (h : sameBlock c d) :
    linePos ((a, c) : Ln P Q R S) = linePos (a, d) := by sorry
