-- Prove2me | Theorems.hex_68.hex_ef.Thm_GlobalTheory_CompanionTheory_DiracK_cliff_hg
-- name    : GlobalTheory.CompanionTheory.DiracK.cliff_hg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:05:53.229143+00:00
-- url     : https://prove2.me/theorems/68efbfdd-116f-5eb4-ad46-d43c7e5541dc
-- title:
--   Dirac K: cliff hg
-- statement:
--   The Dirac K construction uses the cliff hg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L501-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L501-L506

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
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.DiracK.cliff_hg {c : Fin n → Fin n → Matrix ι ι ℂ} (h : IsCliff c) (a b d e : Fin n) :
    c a b * c d e + c d e * c a b = if a = e ∧ b = d then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by sorry
