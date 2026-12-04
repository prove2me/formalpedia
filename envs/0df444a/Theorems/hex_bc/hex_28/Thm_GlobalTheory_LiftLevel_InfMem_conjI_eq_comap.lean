-- Prove2me | Theorems.hex_bc.hex_28.Thm_GlobalTheory_LiftLevel_InfMem_conjI_eq_comap
-- name    : GlobalTheory.LiftLevel.InfMem.conjI_eq_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:18:47.690116+00:00
-- url     : https://prove2.me/theorems/bc28a479-714d-5197-9400-84d0b912ea62
-- title:
--   Inf Mem: conj I eq comap
-- statement:
--   The Inf Mem construction uses the conj I eq comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemConjugatePlacesProductIdealOfForallConjPlace.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemConjugatePlacesProductIdealOfForallConjPlace.lean#L12-L13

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

theorem GlobalTheory.LiftLevel.InfMem.conjI_eq_comap (D : D7) (P : Ideal (𝓞 D.host.E)) : conjI P = P.comap GlobalTheory.SW.Lev.bar := by sorry
