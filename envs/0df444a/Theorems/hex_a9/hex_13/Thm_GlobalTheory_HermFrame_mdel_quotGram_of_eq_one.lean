-- Prove2me | Theorems.hex_a9.hex_13.Thm_GlobalTheory_HermFrame_mdel_quotGram_of_eq_one
-- name    : GlobalTheory.HermFrame.mdel_quotGram_of_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:17.887057+00:00
-- url     : https://prove2.me/theorems/a9138b70-39bb-50c5-9669-23b3247f52a0
-- title:
--   Herm Frame: mdel quot Gram of eq one
-- statement:
--   The Herm Frame construction uses the mdel quot Gram of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L123-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L123-L141

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChgFromBlocksEqOne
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {m l n : Type} [Fintype m] [Fintype l] [Fintype n] [DecidableEq m]
  [DecidableEq l] [DecidableEq n]

theorem GlobalTheory.HermFrame.mdel_quotGram_of_eq_one {K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : E}
    (h : MContDiffAt 1 K z) (h1 : K z = 1) (ξ : E) :
    mdel (fun x => quotGram (K x)) z ξ = (mdel K z ξ).toBlocks₂₂ := by sorry
