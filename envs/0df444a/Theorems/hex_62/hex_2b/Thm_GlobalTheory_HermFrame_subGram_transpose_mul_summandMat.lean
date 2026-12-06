-- Prove2me | Theorems.hex_62.hex_2b.Thm_GlobalTheory_HermFrame_subGram_transpose_mul_summandMat
-- name    : GlobalTheory.HermFrame.subGram_transpose_mul_summandMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:25.173945+00:00
-- url     : https://prove2.me/theorems/622b51f1-e9a7-537e-bba8-8c2d5f47de57
-- title:
--   Herm Frame: sub Gram transpose mul summand Mat
-- statement:
--   The Herm Frame construction uses the sub Gram transpose mul summand Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L71-L79

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {m m' t l n : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]
variable {e : m' ⊕ t ≃ m} {K : Matrix (m ⊕ l) (m ⊕ l) ℂ} {K' : Matrix (m' ⊕ l) (m' ⊕ l) ℂ}

theorem GlobalTheory.HermFrame.subGram_transpose_mul_summandMat
    (hK : K.submatrix (Sum.map (fun a => e (Sum.inl a)) id)
      (Sum.map (fun a => e (Sum.inl a)) id) = K')
    (h0 : ∀ (a : m' ⊕ l) (b : t), K (Sum.map (fun a => e (Sum.inl a)) id a) (Sum.inl (e (Sum.inr b))) = 0 ∧
      K (Sum.inl (e (Sum.inr b))) (Sum.map (fun a => e (Sum.inl a)) id a) = 0) :
    (subGram K)ᵀ * summandMat e = summandMat e * (subGram K')ᵀ := by sorry
