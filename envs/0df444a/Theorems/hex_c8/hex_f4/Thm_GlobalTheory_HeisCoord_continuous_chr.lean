-- Prove2me | Theorems.hex_c8.hex_f4.Thm_GlobalTheory_HeisCoord_continuous_chr
-- name    : GlobalTheory.HeisCoord.continuous_chr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:14:14.582923+00:00
-- url     : https://prove2.me/theorems/c8f41cb8-5244-5950-b5b1-4e5a0fc6532e
-- title:
--   Heis Coord: continuous chr
-- statement:
--   The Heis Coord construction uses the continuous chr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L105-L109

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

theorem GlobalTheory.HeisCoord.continuous_chr (d : FJDat L A B ι) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) :
    Continuous (d.chr ψ) := by sorry
