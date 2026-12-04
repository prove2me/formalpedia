-- Prove2me | Theorems.hex_4b.hex_e9.Thm_GlobalTheory_HeisCoord_fix_of_perp
-- name    : GlobalTheory.HeisCoord.fix_of_perp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:14:15.608346+00:00
-- url     : https://prove2.me/theorems/4be986b6-6117-533e-ba1d-f9f735889fe5
-- title:
--   Heis Coord: fix of perp
-- statement:
--   The Heis Coord construction uses the fix of perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L115-L120

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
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
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.HeisCoord.fix_of_perp {g : GA D B} {h : GA D A} (hg : EmbRel B A ι g h) {v : B.V} (hv : ∀ x, B.hD v (ι x) = 0) :
    Formalism.L2.Theta.mt B g *ᵥ vecA B v = vecA B v := by sorry
