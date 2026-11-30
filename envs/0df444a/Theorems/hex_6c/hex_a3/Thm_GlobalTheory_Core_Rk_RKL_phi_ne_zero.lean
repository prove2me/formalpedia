-- Prove2me | Theorems.hex_6c.hex_a3.Thm_GlobalTheory_Core_Rk_RKL_phi_ne_zero
-- name    : GlobalTheory.Core.Rk.RKL.phi_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:21:14.341326+00:00
-- url     : https://prove2.me/theorems/6ca356ce-42e7-5652-a666-d9e4c00d8076
-- title:
--   RKL: phi ne zero
-- statement:
--   The RKL construction uses the phi ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L220-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L220-L225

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

theorem GlobalTheory.Core.Rk.RKL.phi_ne_zero (h : RKL D Am u) : Phi D Am u ≠ 0 := by sorry
