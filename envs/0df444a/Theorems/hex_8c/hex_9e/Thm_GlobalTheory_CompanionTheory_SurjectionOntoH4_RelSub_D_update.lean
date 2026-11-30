-- Prove2me | Theorems.hex_8c.hex_9e.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_D_update
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.D_update
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:25.427037+00:00
-- url     : https://prove2.me/theorems/8c9e0d6f-f6bf-52e8-a9d3-529a88a406a8
-- title:
--   Rel Sub: D update
-- statement:
--   The Rel Sub construction uses the D update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L231-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L231-L237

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
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.D_update {a : ℕ} (x : Fin a → A) (i : Fin a) (v : A) :
    (fun k => KaehlerDifferential.D K A (Function.update x i v k)) =
      Function.update (fun k => KaehlerDifferential.D K A (x k)) i (KaehlerDifferential.D K A v) := by sorry
