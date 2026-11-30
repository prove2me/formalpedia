-- Prove2me | Theorems.hex_4a.hex_d7.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_step1
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.step1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:01:12.884984+00:00
-- url     : https://prove2.me/theorems/4ad7cd3b-f336-561d-afc8-41fbdb012857
-- title:
--   Lemma H: step1
-- statement:
--   The Lemma H construction uses the step1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L326-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L326-L404

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.step1 (lam : Fin n → ℤ) (hl : StrictAnti lam) (ν : Fin n → ℤ) (hν : Antitone ν)
    (hD : DomLE (wtR ν) (m0 lam)) (w : Equiv.Perm (Fin n))
    (hw : Antitone (fun a => wtR ν (w a) - rhoV n (w a))) {k : ℕ} (hk : k ≤ n) :
    ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), (wtR ν (w a) - rhoV n (w a)) ≤
      ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), (m0 lam a - rhoV n a) := by sorry
