-- Prove2me | Theorems.hex_73.hex_05.Thm_GlobalTheory_DivTransfer_mulVec_diag
-- name    : GlobalTheory.DivTransfer.mulVec_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:38.812405+00:00
-- url     : https://prove2.me/theorems/73055a81-fdf8-5c69-8e43-d729cac82fd7
-- title:
--   Div Transfer: mul Vec diag
-- statement:
--   The Div Transfer construction uses the mul Vec diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L56-L60

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {O : Subring K}

theorem GlobalTheory.DivTransfer.mulVec_diag (g : Matrix (Fin n) (Fin n) K) (τ z : Fin n → K) :
    (g *ᵥ fun i => τ i * z i) = (g * Matrix.diagonal τ) *ᵥ z := by sorry
