-- Prove2me | Theorems.hex_5d.hex_01.Thm_GlobalTheory_FrobChainSeries_eval_eq
-- name    : GlobalTheory.FrobChainSeries.eval_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:20.633846+00:00
-- url     : https://prove2.me/theorems/5d015d95-4df5-5c17-9217-d94d07494989
-- title:
--   Frob Chain Series: eval eq
-- statement:
--   The Frob Chain Series construction uses the eval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L68-L88

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatiblePowerSeriesValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobChainSeries
open Finset
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.LTTilt
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.FrobChainSeries.eval_eq {A R : Type*} [CommRing A] [CommRing R] (θ : A →+* OC l) (ι : R →+* A) (a : R →+* OC l)
    (hθι : ∀ c, θ (ι c) = a c) (w y : A) (c : ℕ → R) (u : OC l) (hw : ‖(θ w : ℂ_[l])‖ < 1)
    (hS : HasSum (fun i => ((a (c i) * θ w ^ i : OC l) : ℂ_[l])) (u : ℂ_[l]))
    (hd : ∀ M, w ^ M ∣ y - ∑ j ∈ range M, ι (c j) * w ^ j) : θ y = u := by sorry
