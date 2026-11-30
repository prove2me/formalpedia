-- Prove2me | Theorems.hex_b3.hex_ee.Thm_GlobalTheory_Core_Rk_IsPsi_unique
-- name    : GlobalTheory.Core.Rk.IsPsi.unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:20.664502+00:00
-- url     : https://prove2.me/theorems/b3ee7d00-4cb3-512f-8b09-119b2d3b8b7b
-- title:
--   Is Psi: unique
-- statement:
--   The Is Psi construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L29-L30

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

theorem GlobalTheory.Core.Rk.IsPsi.unique {Ψ Ψ'} (h : IsPsi D u Ψ) (h' : IsPsi D u Ψ') : Ψ = Ψ' := by sorry
