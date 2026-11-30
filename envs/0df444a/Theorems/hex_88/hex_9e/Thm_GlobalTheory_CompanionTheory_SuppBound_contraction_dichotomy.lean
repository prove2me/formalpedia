-- Prove2me | Theorems.hex_88.hex_9e.Thm_GlobalTheory_CompanionTheory_SuppBound_contraction_dichotomy
-- name    : GlobalTheory.CompanionTheory.SuppBound.contraction_dichotomy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:42.763952+00:00
-- url     : https://prove2.me/theorems/889e725b-1686-5963-9b7a-b3e2c025c78f
-- title:
--   Supp Bound: contraction dichotomy
-- statement:
--   The Supp Bound construction uses the contraction dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L328-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L328-L441

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.contraction_dichotomy (hn : 0 < n) {x xi y yi d : Matrix (Fin n) (Fin n) ℂ} (hx1 : x * xi = 1) (hx2 : xi * x = 1)
    (hy1 : y * yi = 1) (hy2 : yi * y = 1) (hd1 : d * dᴴ = 1) (hd2 : dᴴ * d = 1) {s M : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hM : 1 ≤ M) (hc : x * xᴴ = s • (y * yᴴ) + (1 - s) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hA : fr (xi * d * yiᴴ) ≤ M) (hN : fr (yᴴ * dᴴ * x) ≤ M) :
    (fr y ≤ bnd M n ∧ fr yi ≤ bnd M n) ∨ (fr (yi * d * yiᴴ) ≤ n * cmp M n ∧ fr (yᴴ * dᴴ * y) ≤ n * cmp M n) := by sorry
