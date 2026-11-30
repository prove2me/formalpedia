-- Prove2me | Theorems.hex_8d.hex_7b.Thm_GlobalTheory_CompanionTheory_OntoForms_iota_mem_relOm_of_D
-- name    : GlobalTheory.CompanionTheory.OntoForms.iota_mem_relOm_of_D
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:27.067714+00:00
-- url     : https://prove2.me/theorems/8d7bfe8e-1ecf-5c9e-945a-4696843b28b1
-- title:
--   Onto Forms: iota mem rel Om of D
-- statement:
--   The Onto Forms construction uses the iota mem rel Om of D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L263-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L263-L283

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}

theorem GlobalTheory.CompanionTheory.OntoForms.iota_mem_relOm_of_D (I : Ideal A) {i : A} (hi : i ∈ I) (k : Fin a) (v : Fin a → Ω[A⁄K])
    (hv : v k = KaehlerDifferential.D K A i) : ιMulti A a v ∈ relOm K I a := by sorry
