-- Prove2me | Theorems.hex_ae.hex_d0.Thm_GlobalTheory_SigDiag_eigenvalues_multiset_eq
-- name    : GlobalTheory.SigDiag.eigenvalues_multiset_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:44.575657+00:00
-- url     : https://prove2.me/theorems/aed0bfd9-d695-52a9-a6e5-cd7b8f5207da
-- title:
--   Sig Diag: eigenvalues multiset eq
-- statement:
--   The Sig Diag construction uses the eigenvalues multiset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSubtypeEqOfMultiset.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSubtypeEqOfMultiset.lean#L8-L16

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSubtypeEqOfMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip Finset
open GlobalTheory GlobalTheory.SigDiag

theorem GlobalTheory.SigDiag.eigenvalues_multiset_eq {n : ℕ} (r : Fin n → ℝ)
    (hA : (Matrix.diagonal (fun i => ((r i : ℝ) : ℂ))).IsHermitian) :
    Multiset.map hA.eigenvalues univ.val = Multiset.map r univ.val := by sorry
