-- Prove2me | Theorems.hex_c4.hex_76.Thm_GlobalTheory_TwoBasesDet_exists_leftInv
-- name    : GlobalTheory.TwoBasesDet.exists_leftInv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:57:04.74857+00:00
-- url     : https://prove2.me/theorems/c4767c27-1a69-53ac-8875-d97e95c0ddd8
-- title:
--   Two Bases Det: exists left Inv
-- statement:
--   The Two Bases Det construction uses the exists left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetValuationsSumZeroSameLocalLattice.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetValuationsSumZeroSameLocalLattice.lean#L9-L25

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetValuationsSumZeroSameLocalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj
open GlobalTheory GlobalTheory.TwoBasesDet

theorem GlobalTheory.TwoBasesDet.exists_leftInv {K : Type} [Field K] {n g : ℕ} (b : Fin n → Fin g → K)
    (hb : LinearIndependent K b) :
    ∃ A : Matrix (Fin n) (Fin g) K, ∀ i j, ∑ k, A i k * b j k = if i = j then 1 else 0 := by sorry
