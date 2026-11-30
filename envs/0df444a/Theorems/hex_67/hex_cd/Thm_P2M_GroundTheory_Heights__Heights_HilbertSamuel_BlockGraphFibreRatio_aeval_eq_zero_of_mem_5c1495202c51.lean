-- Prove2me | Theorems.hex_67.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_eq_zero_of_mem_5c1495202c51
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_eq_zero_of_mem_5c1495202c51
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:43.197159+00:00
-- url     : https://prove2.me/theorems/67cd809c-7f9a-5f6d-8b7e-9cbc71495a68
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval eq zero of mem 5c1495202c51: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval eq zero o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval eq zero of mem 5c1495202c51 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval eq zero of mem 5c1495202c51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L35-L39

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_eq_zero_of_mem_5c1495202c51 {Ω : Type} [Field Ω] {v : (Σ k, ι k) → Ω} {f : MRing ι}
    (hf : f ∈ mCoordIdeal v) : aeval v f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphFibreRatio».«aeval_eq_zero_of_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_eq_zero_of_mem_5c1495202c51
