-- Prove2me | Theorems.hex_a2.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.act_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:14:15.934434+00:00
-- url     : https://prove2.me/theorems/a218c960-6432-50b2-9b4f-953cc3fbb126
-- title:
--   Heisenberg Weil Matrices: act one
-- statement:
--   The Heisenberg Weil Matrices construction uses the act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WeilIdempotents.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WeilIdempotents.lean#L91-L92

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.act_one {A B : HSp D} (x : WA A B) : act 1 x = x := by sorry
