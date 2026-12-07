-- Prove2me | Theorems.hex_cb.hex_e8.Thm_GlobalTheory_ColmezLift_pow_q_dvd
-- name    : GlobalTheory.ColmezLift.pow_q_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:57.987517+00:00
-- url     : https://prove2.me/theorems/cbe8263a-c819-5e03-965b-19d49bcbf985
-- title:
--   Colmez Lift: pow q dvd
-- statement:
--   The Colmez Lift construction uses the pow q dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusLiftLubinTate.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusLiftLubinTate.lean#L16-L22

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_63.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusLiftLubinTate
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
open GlobalTheory GlobalTheory.ColmezLift
variable {A : Type} [CommRing A]

theorem GlobalTheory.ColmezLift.pow_q_dvd {l : ℕ} [Fact l.Prime] {p : A} (hl : (l : A) ∈ Ideal.span {p}) {f : ℕ} (hf : 1 ≤ f)
    {a b : A} {n : ℕ} (h : p ^ (n + 1) ∣ a - b) : p ^ (n + 1 + 1) ∣ a ^ l ^ f - b ^ l ^ f := by sorry
