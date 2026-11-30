-- Prove2me | Theorems.hex_8d.hex_23.Thm_GlobalTheory_CompanionTheory_OntoForms_mem_of_span
-- name    : GlobalTheory.CompanionTheory.OntoForms.mem_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:21.471125+00:00
-- url     : https://prove2.me/theorems/8d23c687-1808-5151-977a-76a19673cfc0
-- title:
--   Onto Forms: mem of span
-- statement:
--   The Onto Forms construction uses the mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L13-L32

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

theorem GlobalTheory.CompanionTheory.OntoForms.mem_of_span {R M X ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup X]
    [Module R X] [DecidableEq ι] (m : MultilinearMap R (fun _ : ι => M) X) (P : Submodule R X)
    (S : ι → Set M) (U : Finset ι) (hS : ∀ i ∈ U, Submodule.span R (S i) = ⊤)
    (h : ∀ v, (∀ j, v j ∈ S j) → m v ∈ P) :
    ∀ v, (∀ j, j ∉ U → v j ∈ S j) → m v ∈ P := by sorry
