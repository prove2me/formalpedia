-- Prove2me | Theorems.hex_8d.hex_66.Thm_GlobalTheory_CompanionTheory_OntoForms_sub_mem_of_congr
-- name    : GlobalTheory.CompanionTheory.OntoForms.sub_mem_of_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:26.616775+00:00
-- url     : https://prove2.me/theorems/8d66875e-368b-570c-b9af-e1fdfbc66a24
-- title:
--   Onto Forms: sub mem of congr
-- statement:
--   The Onto Forms construction uses the sub mem of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L34-L57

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

theorem GlobalTheory.CompanionTheory.OntoForms.sub_mem_of_congr {R M X ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [DecidableEq ι] (m : MultilinearMap R (fun _ : ι => M) X)
    (P : Submodule R X) (L : Submodule R M) (hP : ∀ v k, v k ∈ L → m v ∈ P) (U : Finset ι) :
    ∀ u u', (∀ k, k ∉ U → u k = u' k) → (∀ k, u k - u' k ∈ L) → m u - m u' ∈ P := by sorry
