-- Prove2me | Theorems.hex_91.hex_19.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_multilinear_mem_of_span
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.multilinear_mem_of_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:35.933554+00:00
-- url     : https://prove2.me/theorems/91199021-c59a-5bf5-88eb-938e8426a451
-- title:
--   Rel BC: multilinear mem of span
-- statement:
--   The Rel BC construction uses the multilinear mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartFormsBaseChange.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartFormsBaseChange.lean#L13-L49

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.multilinear_mem_of_span {R ι M N : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : MultilinearMap R (fun _ : ι => M) N) (X : ι → Set M) (T : Submodule R N)
    (h : ∀ w : ι → M, (∀ i, w i ∈ X i) → f w ∈ T) (v : ι → M)
    (hv : ∀ i, v i ∈ Submodule.span R (X i)) : f v ∈ T := by sorry
