-- Prove2me | Theorems.hex_cb.hex_42.Thm_GlobalTheory_ThetaVacuumAE_continuous_tmul
-- name    : GlobalTheory.ThetaVacuumAE.continuous_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:45:41.759687+00:00
-- url     : https://prove2.me/theorems/cb4289fc-636a-5e7c-a685-6a93adb59559
-- title:
--   Theta Vacuum AE: continuous tmul
-- statement:
--   The Theta Vacuum AE construction uses the continuous tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L45-L51

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
import Theorems.hex_6a.hex_7b.Thm_GlobalTheory_DualPairCompare_continuous_tmul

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

theorem GlobalTheory.ThetaVacuumAE.continuous_tmul (D : D7) (e : D.host.E) :
    Continuous fun α : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F => (pairA D.host.F 0 α ⊗ₜ[D.host.F] e : AE D) := by sorry
