-- Prove2me | Theorems.hex_c4.hex_6b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassFunctionSumIntegral_mem_levelFin
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.mem_levelFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:17:44.1865+00:00
-- url     : https://prove2.me/theorems/c46b4560-38d6-55fd-86cf-e64dc04a6af5
-- title:
--   Class Function Sum Integral: mem level Fin
-- statement:
--   The Class Function Sum Integral construction uses the mem level Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ClassFunctionSumIntegral.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ClassFunctionSumIntegral.lean#L50-L50

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {K : Subgroup (GL (Fin V.rank) (Lev.EAf D))}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.mem_levelFin (w : GA D V) : (finHom V).rangeRestrict w ∈ levelFin V K ↔ Lev.finE V w ∈ K := by sorry
