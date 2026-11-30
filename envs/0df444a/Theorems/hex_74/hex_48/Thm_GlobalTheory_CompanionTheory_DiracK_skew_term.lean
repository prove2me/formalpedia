-- Prove2me | Theorems.hex_74.hex_48.Thm_GlobalTheory_CompanionTheory_DiracK_skew_term
-- name    : GlobalTheory.CompanionTheory.DiracK.skew_term
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:48.654135+00:00
-- url     : https://prove2.me/theorems/74489e11-af64-5851-ad3b-e2824c435878
-- title:
--   Dirac K: skew term
-- statement:
--   The Dirac K construction uses the skew term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L465-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L465-L473

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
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
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount

theorem GlobalTheory.CompanionTheory.DiracK.skew_term {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : Module.End ℂ V) (M N : Matrix ι ι ℂ) (hP : ∀ x y : V, ⟪P x, y⟫_ℂ = -⟪x, Q y⟫_ℂ) (hN : Mᴴ = N) (x y : ι → V) :
    ∑ i, ⟪(lft ι P * rgt V M) x i, y i⟫_ℂ = -∑ i, ⟪x i, (lft ι Q * rgt V N) y i⟫_ℂ := by sorry
