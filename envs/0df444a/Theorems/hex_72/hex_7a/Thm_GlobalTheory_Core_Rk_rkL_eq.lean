-- Prove2me | Theorems.hex_72.hex_7a.Thm_GlobalTheory_Core_Rk_rkL_eq
-- name    : GlobalTheory.Core.Rk.rkL_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:38:39.474306+00:00
-- url     : https://prove2.me/theorems/727a7e83-9fd6-51fe-874d-af9659f48ebb
-- title:
--   Rk: rk L eq
-- statement:
--   The Rk construction uses the rk L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L208-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L208-L212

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

theorem GlobalTheory.Core.Rk.rkL_eq (h : PhiRat D Am u) : rkL D Am u = rkC (D.mem u).C (D.mem u).A (D.mem u).P := by sorry
