-- Prove2me | Theorems.hex_6d.hex_5d.Thm_GlobalTheory_OddFrame_mdiff_det_evM
-- name    : GlobalTheory.OddFrame.mdiff_det_evM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:36:19.92204+00:00
-- url     : https://prove2.me/theorems/6d5d5e3e-f089-434a-99ec-8fbba83dda75
-- title:
--   Odd Frame: mdiff det ev M
-- statement:
--   The Odd Frame construction uses the mdiff det ev M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L236-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L236-L252

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.mdiff_det_evM {r : ℕ} (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) {F : Fin r → ℍ → ℂ}
    (hF : ∀ j, MDiff (F j)) : MDiff (fun τ => (evM s w F τ).det) := by sorry
