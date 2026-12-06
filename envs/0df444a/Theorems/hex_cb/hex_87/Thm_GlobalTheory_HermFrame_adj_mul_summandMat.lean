-- Prove2me | Theorems.hex_cb.hex_87.Thm_GlobalTheory_HermFrame_adj_mul_summandMat
-- name    : GlobalTheory.HermFrame.adj_mul_summandMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:34.555155+00:00
-- url     : https://prove2.me/theorems/cb8777d6-4dc0-5ff6-bfcf-358488baf624
-- title:
--   Herm Frame: adj mul summand Mat
-- statement:
--   The Herm Frame construction uses the adj mul summand Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L148-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L148-L156

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
  {m m' t l : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]

theorem GlobalTheory.HermFrame.adj_mul_summandMat {A : Matrix m m ℂ} {A' : Matrix m' m' ℂ} {J : Matrix m m' ℂ}
    (hJ : Jᴴ * J = 1) (h : Aᵀ * J = J * A'ᵀ) (Q : Matrix l l ℂ) (b c : Matrix m' l ℂ) :
    adj Q A (J * b) * (J * c) = adj Q A' b * c := by sorry
