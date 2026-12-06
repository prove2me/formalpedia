-- Prove2me | Theorems.hex_8a.hex_df.Thm_GlobalTheory_HermFrame_chg_submatrix_first
-- name    : GlobalTheory.HermFrame.chg_submatrix_first
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:17.501595+00:00
-- url     : https://prove2.me/theorems/8adf6906-ede8-523c-b899-a710a7834f42
-- title:
--   Herm Frame: chg submatrix first
-- statement:
--   The Herm Frame construction uses the chg submatrix first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L75-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L75-L94

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChgFromBlocksEqOne
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {m l n : Type} [Fintype m] [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq l]
  [DecidableEq n]

theorem GlobalTheory.HermFrame.chg_submatrix_first (A₁ : Matrix m m ℂ) (B : Matrix m (l ⊕ n) ℂ) (A₂ : Matrix l l ℂ)
    (C : Matrix l n ℂ) (A₃ : Matrix n n ℂ) (H : Matrix (m ⊕ (l ⊕ n)) (m ⊕ (l ⊕ n)) ℂ) :
    (chg (fromBlocks A₁ B 0 (fromBlocks A₂ C 0 A₃)) H).submatrix (Sum.map id Sum.inl)
        (Sum.map id Sum.inl) =
      chg (fromBlocks A₁ (B.submatrix id Sum.inl) 0 A₂)
        (H.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl)) := by sorry
