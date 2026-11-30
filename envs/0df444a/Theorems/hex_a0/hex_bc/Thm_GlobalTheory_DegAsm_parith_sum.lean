-- Prove2me | Theorems.hex_a0.hex_bc.Thm_GlobalTheory_DegAsm_parith_sum
-- name    : GlobalTheory.DegAsm.parith_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:46:01.740639+00:00
-- url     : https://prove2.me/theorems/a0bc656b-5e4b-55e1-be3b-8865e5b768ad
-- title:
--   Deg Asm: parith sum
-- statement:
--   The Deg Asm construction uses the parith sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L224-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairBdMulDatBdLe.lean#L224-L288

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm

theorem GlobalTheory.DegAsm.parith_sum (K : Type) [Field K] [NumberField K] [StarRing K] (k g r T : ℕ) (hr : 1 ≤ r) (A S S' Del Del' Db Db' : ℝ)
    (hA : 1 ≤ A) (hS : 1 ≤ S) (hS' : 1 ≤ S') (hD : 1 ≤ Del) (hD' : 1 ≤ Del') (hDb : 1 ≤ Db) (hDb' : 1 ≤ Db')
    (hDA : Del ≤ A * S ^ 2) (hDA' : Del' ≤ A * S' ^ 2) (hDbA : Db ≤ (A * S ^ 2) ^ r) (hDbA' : Db' ≤ (A * S' ^ 2) ^ r)
    (hT : 1 ≤ T) (hTA : (T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K ≤ A) (hc : cf K ≤ 4 * r) (hv : 1 ≤ Formalism.HermitianLatticesTheory.vInv K)
    (h8 : 8 ^ (r + 1) ≤ A) (hf : (Formalism.HermitianLatticesTheory.fDeg K : ℝ) ^ 2 ≤ A)
    (hsm : (32 / (g : ℝ)) ^ (k * Formalism.HermitianLatticesTheory.fDeg K) * ((4 * k * Formalism.HermitianLatticesTheory.fDeg K : ℕ) : ℝ) ^ (4 * Formalism.HermitianLatticesTheory.fDeg K) * A ^ 42 ≤ 1 / 2)
    (hco : 2 + 2 * ((20 * (Formalism.HermitianLatticesTheory.fDeg K : ℝ) * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ 2) ^ (2 * (Formalism.HermitianLatticesTheory.fDeg K : ℝ) * (6 + cf K)) *
      (2 * Formalism.HermitianLatticesTheory.vInv K) ^ Formalism.HermitianLatticesTheory.fDeg K) ≤ A ^ 183) :
    ∑ x ∈ Finset.Icc 1 ⌊Del⌋₊, ∑ x' ∈ Finset.Icc 1 ⌊Del'⌋₊, pairBd K k g r T x x' *
      (datBd K k r Del Db ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x * datBd K k r Del' Db' ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x') ≤
      (Del ^ ((k : ℝ) / 2) * (A * S ^ 2) ^ (300000 * r ^ 4) * S ^ (14 * k)) *
        (Del' ^ ((k : ℝ) / 2) * (A * S' ^ 2) ^ (300000 * r ^ 4) * S' ^ (14 * k)) := by sorry
