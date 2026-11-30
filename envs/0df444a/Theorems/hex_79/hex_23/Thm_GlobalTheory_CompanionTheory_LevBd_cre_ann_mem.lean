-- Prove2me | Theorems.hex_79.hex_23.Thm_GlobalTheory_CompanionTheory_LevBd_cre_ann_mem
-- name    : GlobalTheory.CompanionTheory.LevBd.cre_ann_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:13.601165+00:00
-- url     : https://prove2.me/theorems/79236016-b04a-5ec5-8a8e-f1ae5b0d2a53
-- title:
--   Lev Bd: cre ann mem
-- statement:
--   The Lev Bd construction uses the cre ann mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L475-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L475-L490

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevBd.cre_ann_mem {lev : Fin n → ℕ} {j : ℕ} {y : Cq n V} (hy : y ∈ chU lev j) {k l : Lt n} (hk : inUU lev k)
    (hl : inUU lev l) : creL k (annL l y) ∈ chU lev j := by sorry
