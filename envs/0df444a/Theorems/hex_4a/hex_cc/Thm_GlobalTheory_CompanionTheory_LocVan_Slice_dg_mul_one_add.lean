-- Prove2me | Theorems.hex_4a.hex_cc.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_dg_mul_one_add
-- name    : GlobalTheory.CompanionTheory.LocVan.Slice.dg_mul_one_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:03:24.204647+00:00
-- url     : https://prove2.me/theorems/4accd047-1ed7-59dc-ac88-5dc971210201
-- title:
--   Slice: dg mul one add
-- statement:
--   The Slice construction uses the dg mul one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L25-L30

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Slice

theorem GlobalTheory.CompanionTheory.LocVan.Slice.dg_mul_one_add {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ)
    (hZ : ∀ i, Z i i = 0) : dg (Matrix.diagonal a * (1 + Z)) = Matrix.diagonal a := by sorry
