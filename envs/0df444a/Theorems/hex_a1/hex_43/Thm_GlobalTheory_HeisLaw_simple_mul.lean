-- Prove2me | Theorems.hex_a1.hex_43.Thm_GlobalTheory_HeisLaw_simple_mul
-- name    : GlobalTheory.HeisLaw.simple_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:26.542684+00:00
-- url     : https://prove2.me/theorems/a143925f-97d9-5335-a552-d467e552a6ea
-- title:
--   Heis Law: simple mul
-- statement:
--   The Heis Law construction uses the simple mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentActionCocycle.lean#L221-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentActionCocycle.lean#L221-L230

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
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
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
variable (d : FJDat L A B ι)

theorem GlobalTheory.HeisLaw.simple_mul {n n' : GA D B} (hn : n ∈ d.N) (hn' : n' ∈ d.N) (i j : Fin d.ρ) (hij : j.1 = i.1 + 1) :
    hA B (actV B (n * n') (d.e j)) (vecA B (d.f i)) =
      hA B (actV B n (d.e j)) (vecA B (d.f i)) + hA B (actV B n' (d.e j)) (vecA B (d.f i)) := by sorry
