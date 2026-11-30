-- Prove2me | Theorems.hex_5e.hex_28.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_exceptional_ideal_le_span_pos_degree
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.exceptional_ideal_le_span_pos_degree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:07.700379+00:00
-- url     : https://prove2.me/theorems/5e2801ca-3bad-5b33-ba93-f689edfb88fd
-- title:
--   Surjection Onto H4: exceptional ideal le span pos degree
-- statement:
--   The Surjection Onto H4 construction uses the exceptional ideal le span pos degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExceptionalIdealLeSpanPosDegree.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExceptionalIdealLeSpanPosDegree.lean#L32-L48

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.exceptional_ideal_le_span_pos_degree : ∀ {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d)) (x : R0 K n d S),
    x ∈ I0 n K S → x ∈ Submodule.span K {y : R0 K n d S |
      ∃ (g : Gam n d) (hg : g ∈ (cone S : AddSubmonoid (Gam n d))), 1 ≤ tdeg g ∧ y = mon K g hg} := by sorry
