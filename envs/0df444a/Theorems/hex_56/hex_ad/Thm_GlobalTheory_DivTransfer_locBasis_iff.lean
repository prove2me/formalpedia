-- Prove2me | Theorems.hex_56.hex_ad.Thm_GlobalTheory_DivTransfer_locBasis_iff
-- name    : GlobalTheory.DivTransfer.locBasis_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:34.043855+00:00
-- url     : https://prove2.me/theorems/56addf83-0425-5bd2-9660-91b1e4ba8ffc
-- title:
--   Div Transfer: loc Basis iff
-- statement:
--   The Div Transfer construction uses the loc Basis iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L62-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L62-L92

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

theorem GlobalTheory.DivTransfer.locBasis_iff (x : Matrix (Fin n) (Fin n) K) {τ : Fin n → K} (hτ : ∀ i, τ i ≠ 0) :
    (∃ g, LocBasis O x τ g) ↔ ∃ a ∈ GLint (Fin n) O, ∃ b ∈ GLint (Fin n) O,
      x = (a : Matrix (Fin n) (Fin n) K) * Matrix.diagonal τ * (b : Matrix (Fin n) (Fin n) K) := by sorry
