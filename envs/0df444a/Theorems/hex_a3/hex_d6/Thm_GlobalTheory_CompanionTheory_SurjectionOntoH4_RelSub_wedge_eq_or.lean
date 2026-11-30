-- Prove2me | Theorems.hex_a3.hex_d6.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_wedge_eq_or
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.wedge_eq_or
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:38.121134+00:00
-- url     : https://prove2.me/theorems/a3d615b5-b040-57a0-9f11-076002ae90e8
-- title:
--   Rel Sub: wedge eq or
-- statement:
--   The Rel Sub construction uses the wedge eq or property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L68-L86

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.wedge_eq_or {a : ℕ} (f : Fin a → E n d) (D : {D : Finset (E n d) // D.card = a})
    (hf : Function.Injective f) (hD : ∀ i, f i ∈ D.1) :
    wedge (K := K) f = wedge (enumD D) ∨ wedge (K := K) f = -wedge (enumD D) := by sorry
