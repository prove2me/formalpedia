-- Prove2me | Theorems.hex_7d.hex_90.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_single_mul_mem_span_tdeg_pos
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.single_mul_mem_span_tdeg_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:17.280334+00:00
-- url     : https://prove2.me/theorems/7d907cb3-f9ae-57d8-a8ac-f3ff76de79bc
-- title:
--   Surjection Onto H4: single mul mem span tdeg pos
-- statement:
--   The Surjection Onto H4 construction uses the single mul mem span tdeg pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExceptionalIdealLeSpanPosDegree.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExceptionalIdealLeSpanPosDegree.lean#L10-L30

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.single_mul_mem_span_tdeg_pos {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d))
    (m : (cone S : AddSubmonoid (Gam n d))) (a : K) (x : R0 K n d S)
    (hx : x ∈ Submodule.span K {y : R0 K n d S | ∃ (g : Gam n d) (hg : g ∈ (cone S : AddSubmonoid (Gam n d))),
      1 ≤ tdeg g ∧ y = mon K g hg}) :
    (AddMonoidAlgebra.single m a : R0 K n d S) * x ∈ Submodule.span K {y : R0 K n d S |
      ∃ (g : Gam n d) (hg : g ∈ (cone S : AddSubmonoid (Gam n d))), 1 ≤ tdeg g ∧ y = mon K g hg} := by sorry
