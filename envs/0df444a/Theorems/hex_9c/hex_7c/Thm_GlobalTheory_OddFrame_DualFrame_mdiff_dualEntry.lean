-- Prove2me | Theorems.hex_9c.hex_7c.Thm_GlobalTheory_OddFrame_DualFrame_mdiff_dualEntry
-- name    : GlobalTheory.OddFrame.DualFrame.mdiff_dualEntry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:30.822797+00:00
-- url     : https://prove2.me/theorems/9c7c2f83-4ee0-5206-a5be-c74a62fb37ad
-- title:
--   Dual Frame: mdiff dual Entry
-- statement:
--   The Dual Frame construction uses the mdiff dual Entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualOddFrameCuspForms.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualOddFrameCuspForms.lean#L111-L123

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualOddFrameCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame GlobalTheory.OddFrame.DualFrame
variable {r : ℕ} (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ)
variable {s w F}

theorem GlobalTheory.OddFrame.DualFrame.mdiff_dualEntry (hF : ∀ j, MDiff (F j)) (hA : ∀ τ, (evM s w F τ).det ≠ 0) (i j : Fin r) :
    MDiff (dualEntry s w F i j) := by sorry
