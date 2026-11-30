-- Prove2me | Theorems.hex_63.hex_70.Thm_GlobalTheory_Core_Rk_htPsiLe_iff_exists
-- name    : GlobalTheory.Core.Rk.htPsiLe_iff_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:56.121136+00:00
-- url     : https://prove2.me/theorems/6370c7b5-8e33-5064-932c-40e4916e80b3
-- title:
--   Rk: ht Psi Le iff exists
-- statement:
--   The Rk construction uses the ht Psi Le iff exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L64-L73

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.htPsiLe_iff_exists (h : ℝ) : HtPsiLe D u h ↔ ∃ Ψ, IsPsi D u Ψ ∧
    (Ψ ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X (Pt D u).b (Pt D u).X Ψ ≤ h) := by sorry
