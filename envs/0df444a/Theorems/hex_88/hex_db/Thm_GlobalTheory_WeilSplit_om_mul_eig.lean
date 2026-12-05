-- Prove2me | Theorems.hex_88.hex_db.Thm_GlobalTheory_WeilSplit_om_mul_eig
-- name    : GlobalTheory.WeilSplit.om_mul_eig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:45.964156+00:00
-- url     : https://prove2.me/theorems/88db37e9-bc69-55f1-9f11-e712fb1e8f14
-- title:
--   Weil Split: om mul eig
-- statement:
--   The Weil Split construction uses the om mul eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L93-L96

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {R : Type} [CommRing R]

theorem GlobalTheory.WeilSplit.om_mul_eig {G M : Type} [Monoid G] [AddCommGroup M] [Module ℂ M] (om : G →* Module.End ℂ M) {p p₁ p₂ : G}
    {c c₁ c₂ : Circle} {f : M} (hp : p = p₁ * p₂) (h₁ : om p₁ f = (c₁ : ℂ) • f) (h₂ : om p₂ f = (c₂ : ℂ) • f)
    (hc : c = c₂ * c₁) : om p f = (c : ℂ) • f := by sorry
