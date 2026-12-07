-- Prove2me | Theorems.hex_b6.hex_43.Thm_GlobalTheory_CompanionTheory_SiegelConj_eq_sum_pr
-- name    : GlobalTheory.CompanionTheory.SiegelConj.eq_sum_pr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:25:26.646533+00:00
-- url     : https://prove2.me/theorems/b6432119-cae5-5daf-8074-3d783d223d8d
-- title:
--   Siegel Conj: eq sum pr
-- statement:
--   The Siegel Conj construction uses the eq sum pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L61-L73

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
variable {R : Type} [CommRing R] {n r : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelConj.eq_sum_pr {X Y : Matrix (Fin n) (Fin r) R} {X' Y' : Matrix (Fin r) (Fin n) R} {a : Matrix (Fin n) (Fin n) R}
    {d d' : Fin r → R} (hX : a * X = X * diagonal d) (hY : a * Y = Y * diagonal d')
    (hZ : a * (1 - X * Y' - Y * X') = 1 - X * Y' - Y * X') (f : Idx r → R)
    (f1 : ∀ i, f (.inl i) = d i) (f2 : ∀ u, f (.inr (.inl u)) = 1) (f3 : ∀ i, f (.inr (.inr i)) = d' i) :
    a = ∑ α, f α • pr X Y X' Y' α := by sorry
