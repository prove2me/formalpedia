-- Prove2me | Theorems.hex_ba.hex_31.Thm_GlobalTheory_ThetaVacuumAE_exists_fg_coord
-- name    : GlobalTheory.ThetaVacuumAE.exists_fg_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:45:43.052256+00:00
-- url     : https://prove2.me/theorems/ba317674-e08c-5a13-a2b5-80ea11fe0cbe
-- title:
--   Theta Vacuum AE: exists fg coord
-- statement:
--   The Theta Vacuum AE construction uses the exists fg coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L35-L43

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaVacuumAE
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ThetaVacuumAE.exists_fg_coord {D : D7} (V : HSp D) :
    ∃ M : Submodule ℤ D.host.E, M.FG ∧ ∀ x ∈ L0c D V, ∀ i, x i ∈ M ∧ star (x i) ∈ M := by sorry
