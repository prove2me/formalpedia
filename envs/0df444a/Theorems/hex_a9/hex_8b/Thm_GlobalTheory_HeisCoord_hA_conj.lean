-- Prove2me | Theorems.hex_a9.hex_8b.Thm_GlobalTheory_HeisCoord_hA_conj
-- name    : GlobalTheory.HeisCoord.hA_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:14:15.40878+00:00
-- url     : https://prove2.me/theorems/a98b1c4f-443c-5ec0-93c3-b9db31ceed75
-- title:
--   Heis Coord: h A conj
-- statement:
--   The Heis Coord construction uses the h A conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L128-L133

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

theorem GlobalTheory.HeisCoord.hA_conj {g : GA D B} (n : GA D B) {v w : B.V} (hv : Formalism.L2.Theta.mt B g *ᵥ vecA B v = vecA B v)
    (hw : Formalism.L2.Theta.mt B g *ᵥ vecA B w = vecA B w) :
    hA B (actV B (g * n * g⁻¹) v) (vecA B w) = hA B (actV B n v) (vecA B w) := by sorry
