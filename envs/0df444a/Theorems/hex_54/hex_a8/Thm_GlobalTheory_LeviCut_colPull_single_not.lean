-- Prove2me | Theorems.hex_54.hex_a8.Thm_GlobalTheory_LeviCut_colPull_single_not
-- name    : GlobalTheory.LeviCut.colPull_single_not
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:37:33.829483+00:00
-- url     : https://prove2.me/theorems/54a8193f-8c5b-5fb6-9169-8a284aaec771
-- title:
--   Levi Cut: col Pull single not
-- statement:
--   The Levi Cut construction uses the col Pull single not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLatticeSubstIncreasingMapStable.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLatticeSubstIncreasingMapStable.lean#L23-L27

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_18.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeSubstIncreasingMapStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem GlobalTheory.LeviCut.colPull_single_not {k N : ℕ} {τ : Fin k → Fin N} {y : Fin N} (hy : y ∉ Set.range τ) :
    colPull τ (Pi.single y 1) = 0 := by sorry
