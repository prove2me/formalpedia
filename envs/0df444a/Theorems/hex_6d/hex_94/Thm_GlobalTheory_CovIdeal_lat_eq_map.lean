-- Prove2me | Theorems.hex_6d.hex_94.Thm_GlobalTheory_CovIdeal_lat_eq_map
-- name    : GlobalTheory.CovIdeal.lat_eq_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:37:21.532481+00:00
-- url     : https://prove2.me/theorems/6d94b3a3-e94b-571d-b6ed-b6e47d7c0dea
-- title:
--   Cov Ideal: lat eq map
-- statement:
--   The Cov Ideal construction uses the lat eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLatticeCovolumeInverseIdeal.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLatticeCovolumeInverseIdeal.lean#L23-L34

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_13.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeCovolumeInverseIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CovIdeal
open GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.CovIdeal.lat_eq_map (I : FractionalIdeal (𝓞 E)⁰ E) :
    lat E I = (I : Submodule (𝓞 E) E).map (LinearMap.single (𝓞 E) (fun _ : Fin 1 => E) 0) := by sorry
