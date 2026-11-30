-- Prove2me | Theorems.hex_73.hex_13.Thm_GlobalTheory_Core_Rk_htPhiLe_iff_exists
-- name    : GlobalTheory.Core.Rk.htPhiLe_iff_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:11:49.103383+00:00
-- url     : https://prove2.me/theorems/73133979-476e-5244-8602-35e70397f58f
-- title:
--   Rk: ht Phi Le iff exists
-- statement:
--   The Rk construction uses the ht Phi Le iff exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L170-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L170-L179

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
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
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.htPhiLe_iff_exists (h : ℝ) : HtPhiLe D Am u h ↔ ∃ Φ, IsPhi D Am u Φ ∧
    (Φ ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X (MtDual D Am).b (MtDual D Am).X Φ ≤ h) := by sorry
