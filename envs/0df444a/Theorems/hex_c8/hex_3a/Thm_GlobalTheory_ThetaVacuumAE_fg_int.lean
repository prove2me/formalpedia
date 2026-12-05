-- Prove2me | Theorems.hex_c8.hex_3a.Thm_GlobalTheory_ThetaVacuumAE_fg_int
-- name    : GlobalTheory.ThetaVacuumAE.fg_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:10:33.628499+00:00
-- url     : https://prove2.me/theorems/c83add88-e269-5317-a636-46d3e10228ca
-- title:
--   Theta Vacuum AE: fg int
-- statement:
--   The Theta Vacuum AE construction uses the fg int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L32-L33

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

theorem GlobalTheory.ThetaVacuumAE.fg_int {E : Type} [Field E] [NumberField E] {M : Submodule (𝓞 E) E} (h : M.FG) : (M.restrictScalars ℤ).FG := by sorry
