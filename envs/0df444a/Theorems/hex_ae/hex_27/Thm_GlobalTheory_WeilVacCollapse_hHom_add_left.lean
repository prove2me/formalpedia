-- Prove2me | Theorems.hex_ae.hex_27.Thm_GlobalTheory_WeilVacCollapse_hHom_add_left
-- name    : GlobalTheory.WeilVacCollapse.hHom_add_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:26:29.176252+00:00
-- url     : https://prove2.me/theorems/ae279617-f549-54e7-b4aa-8859ae06e7e7
-- title:
--   Weil Vac Collapse: h Hom add left
-- statement:
--   The Weil Vac Collapse construction uses the h Hom add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/SymplHAddRight.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/SymplHAddRight.lean#L14-L16

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.WeilVacCollapse
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilVacCollapse.hHom_add_left (V W : HSp D) (x x' y : WA V W) : hHom V W (x + x') y = hHom V W x y + hHom V W x' y := by sorry
