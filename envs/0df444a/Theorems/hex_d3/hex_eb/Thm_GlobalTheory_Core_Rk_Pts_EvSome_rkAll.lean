-- Prove2me | Theorems.hex_d3.hex_eb.Thm_GlobalTheory_Core_Rk_Pts_EvSome_rkAll
-- name    : GlobalTheory.Core.Rk.Pts.EvSome.rkAll
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:54.461343+00:00
-- url     : https://prove2.me/theorems/d3ebba3e-1297-518f-ac28-66a85aaa625d
-- title:
--   Ev Some: rk All
-- statement:
--   The Ev Some construction uses the rk All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/KerInclOn.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/KerInclOn.lean#L60-L60

import Mathlib
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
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
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)

theorem GlobalTheory.Core.Rk.Pts.EvSome.rkAll {F : Pts} (h : F.EvSome fun _ D u => RK D u) : F.RKAll := by sorry
