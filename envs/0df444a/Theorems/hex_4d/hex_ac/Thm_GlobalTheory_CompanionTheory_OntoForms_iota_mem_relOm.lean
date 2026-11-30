-- Prove2me | Theorems.hex_4d.hex_ac.Thm_GlobalTheory_CompanionTheory_OntoForms_iota_mem_relOm
-- name    : GlobalTheory.CompanionTheory.OntoForms.iota_mem_relOm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:42.94224+00:00
-- url     : https://prove2.me/theorems/4dacbb08-d691-44af-98f1-302232768c1d
-- title:
--   Onto Forms: iota mem rel Om
-- statement:
--   The Onto Forms construction uses the iota mem rel Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L285-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L285-L296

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

theorem GlobalTheory.CompanionTheory.OntoForms.iota_mem_relOm {B : Type} [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (hs : Function.Surjective (algebraMap A B)) (I : Ideal A)
    (hI : ∀ c, algebraMap A B c = 0 → c ∈ I) (v : Fin a → Ω[A⁄K]) (k : Fin a)
    (hv : KaehlerDifferential.map K K A B (v k) = 0) : ιMulti A a v ∈ relOm K I a := by sorry
