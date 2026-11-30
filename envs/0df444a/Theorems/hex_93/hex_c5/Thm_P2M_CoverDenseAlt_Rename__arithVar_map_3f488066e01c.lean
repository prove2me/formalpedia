-- Prove2me | Theorems.hex_93.hex_c5.Thm_P2M_CoverDenseAlt_Rename__arithVar_map_3f488066e01c
-- name    : P2M_CoverDenseAlt_Rename__arithVar_map_3f488066e01c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:54:02.862888+00:00
-- url     : https://prove2.me/theorems/93c5b2b5-3087-5553-b923-9ed7f0b0ae4e
-- title:
--   P2 M Cover Dense Alt Rename  arith Var map 3f488066e01c: P2 M Cover Dense Alt Rename  arith Var map 3f488066e01c
-- statement:
--   The P2 M Cover Dense Alt Rename  arith Var map 3f488066e01c construction uses the P2 M Cover Dense Alt Rename  arith Var map 3f488066e01c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L59-L65

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)

theorem P2M_CoverDenseAlt_Rename__arithVar_map_3f488066e01c {V : Ideal (MRing ι)} {d : ℕ} (h : IsArithVar V d) : IsArithVar (V.map (ren e)) d := by sorry

alias «CoverDenseAlt».«Rename₂».«arithVar_map» := P2M_CoverDenseAlt_Rename__arithVar_map_3f488066e01c
