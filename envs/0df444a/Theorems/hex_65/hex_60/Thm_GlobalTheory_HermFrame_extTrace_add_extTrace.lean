-- Prove2me | Theorems.hex_65.hex_60.Thm_GlobalTheory_HermFrame_extTrace_add_extTrace
-- name    : GlobalTheory.HermFrame.extTrace_add_extTrace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:17.815473+00:00
-- url     : https://prove2.me/theorems/6560abad-064b-514f-911d-2cb56d818c62
-- title:
--   Herm Frame: ext Trace add ext Trace
-- statement:
--   The Herm Frame construction uses the ext Trace add ext Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L220-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChgFromBlocksEqOne.lean#L220-L236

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

theorem GlobalTheory.HermFrame.extTrace_add_extTrace :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
      (m l n : Type) [Fintype m] [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq l]
      [DecidableEq n] (K : E → Matrix (m ⊕ (l ⊕ n)) (m ⊕ (l ⊕ n)) ℂ) (z ξ η : E),
      MContDiffAt 1 K z → (∀ᶠ x in 𝓝 z, (K x).PosDef) →
      extTrace (fun x => (K x).submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl)) z ξ η +
          extTrace (fun x => (K x).submatrix (Equiv.sumAssoc m l n) (Equiv.sumAssoc m l n)) z ξ η =
        extTrace K z ξ η + extTrace (fun x => quotGram (K x)) z ξ η := by sorry
