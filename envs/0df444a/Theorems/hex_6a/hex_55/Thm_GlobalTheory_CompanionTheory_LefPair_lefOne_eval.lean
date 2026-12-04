-- Prove2me | Theorems.hex_6a.hex_55.Thm_GlobalTheory_CompanionTheory_LefPair_lefOne_eval
-- name    : GlobalTheory.CompanionTheory.LefPair.lefOne_eval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:37:48.661508+00:00
-- url     : https://prove2.me/theorems/6a550065-a186-52b5-9059-f7c84c83b879
-- title:
--   Lef Pair: lef One eval
-- statement:
--   The Lef Pair construction uses the lef One eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableGL.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableGL.lean#L81-L94

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_9b.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open GlobalTheory.BCT Formalism.BasicNotions
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LefPair
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ)

theorem GlobalTheory.CompanionTheory.LefPair.lefOne_eval (hD : EllDiag) (hW : WeylAt) [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)]
    (ν : Measure (GL (Fin n) ℂ)) [ν.IsHaarMeasure] (l : DomWeight n) (v : ℂ) (f : GL (Fin n) ℂ → ℂ)
    (h : LefOne ν l v f) (d : GL (Fin n) ℂ) (hd : EllC d) :
    ∫ x, f (twConj (θ n) x d) ∂ν = v * starRingEnd ℂ (chAt l (d * θ n d).val.charpoly) := by sorry
