-- Prove2me | Theorems.hex_5f.hex_d4.Thm_GlobalTheory_RationalSpan_map_mulVec_comp
-- name    : GlobalTheory.RationalSpan.map_mulVec_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:10.470709+00:00
-- url     : https://prove2.me/theorems/5fd40988-950f-4e4d-ab1b-a9dda26c263a
-- title:
--   Rational Span: map mul Vec comp
-- statement:
--   The Rational Span construction uses the map mul Vec comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixEigenspaceImageSpannedRational.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixEigenspaceImageSpannedRational.lean#L31-L36

import Mathlib
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_e3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixEigenspaceImageSpannedRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.RationalSpan

theorem GlobalTheory.RationalSpan.map_mulVec_comp {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (M.map (algebraMap K L)).mulVec (fun i => algebraMap K L (x i)) =
      fun i => algebraMap K L (M.mulVec x i) := by sorry
