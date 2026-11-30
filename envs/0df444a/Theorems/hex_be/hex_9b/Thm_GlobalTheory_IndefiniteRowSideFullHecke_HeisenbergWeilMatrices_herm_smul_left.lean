-- Prove2me | Theorems.hex_be.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_herm_smul_left
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.herm_smul_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:14:59.175397+00:00
-- url     : https://prove2.me/theorems/be9b2c54-4227-5acd-959f-70975eb91e07
-- title:
--   Heisenberg Weil Matrices: herm smul left
-- statement:
--   The Heisenberg Weil Matrices construction uses the herm smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WeilIdempotents.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WeilIdempotents.lean#L58-L59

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.herm_smul_left {A B : HSp D} (c : AE D) (x y : WA A B) : herm (c • x) y = c * herm x y := by sorry
