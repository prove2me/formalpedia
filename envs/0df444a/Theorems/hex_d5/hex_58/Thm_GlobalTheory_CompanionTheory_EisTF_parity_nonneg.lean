-- Prove2me | Theorems.hex_d5.hex_58.Thm_GlobalTheory_CompanionTheory_EisTF_parity_nonneg
-- name    : GlobalTheory.CompanionTheory.EisTF.parity_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:02:27.311785+00:00
-- url     : https://prove2.me/theorems/d5582385-08cc-577f-a71c-cde8336146c7
-- title:
--   Eis TF: parity nonneg
-- statement:
--   The Eis TF construction uses the parity nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L135-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L135-L148

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
variable {ι' : Type}

theorem GlobalTheory.CompanionTheory.EisTF.parity_nonneg {f : ℝ → ℝ} {m : ℕ} (hpos : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hpar : ∀ t, f (-t) = (-1) ^ m * f t) (x : ℝ) :
    0 ≤ f x * (if 0 < x then (1 : ℝ) else (-1) ^ m) := by sorry
