-- Prove2me | Theorems.hex_59.hex_20.Thm_GlobalTheory_LiftLevel_InfMem_mem_liftI
-- name    : GlobalTheory.LiftLevel.InfMem.mem_liftI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:20:51.077576+00:00
-- url     : https://prove2.me/theorems/5920a6fe-e821-5406-b126-1cee1c7d3254
-- title:
--   Inf Mem: mem lift I
-- statement:
--   The Inf Mem construction uses the mem lift I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemConjugatePlacesProductIdealOfForallConjPlace.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemConjugatePlacesProductIdealOfForallConjPlace.lean#L30-L39

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_db.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemConjugatePlacesProductIdealOfForallConjPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftLevel GlobalTheory.LiftLevel.InfMem

theorem GlobalTheory.LiftLevel.InfMem.mem_liftI (D : D7) (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (x : 𝓞 D.host.E)
    (hx : ∀ PP ∈ Pg ∪ Q, x ∈ conjI PP.asIdeal) : x ∈ GlobalTheory.LiftLevel.liftI Pg Q := by sorry
