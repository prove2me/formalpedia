-- Prove2me | Theorems.hex_b6.hex_01.Thm_P2M_CoverDenseAlt_Rename__ptsIntegral_map_b0b604a893c4
-- name    : P2M_CoverDenseAlt_Rename__ptsIntegral_map_b0b604a893c4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:39:56.047046+00:00
-- url     : https://prove2.me/theorems/b6011988-93d6-5370-901b-a23fa426efaf
-- title:
--   P2 M Cover Dense Alt Rename  pts Integral map b0b604a893c4: P2 M Cover Dense Alt Rename  pts Integral map b0b604a893c4
-- statement:
--   The P2 M Cover Dense Alt Rename  pts Integral map b0b604a893c4 construction uses the P2 M Cover Dense Alt Rename  pts Integral map b0b604a893c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L192-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L192-L238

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

theorem P2M_CoverDenseAlt_Rename__ptsIntegral_map_b0b604a893c4 [Nonempty K] (V : Ideal (MRing ι)) (hV : IsMultiHomogIdeal V)
    (hfin : Finite (projPts V)) (g : ((Σ k, ι k) → ℂ) → ℝ) (g' : ((Σ k, ι' k) → ℂ) → ℝ)
    (hg : ∀ (c : K → ℂ) (z : (Σ k, ι' k) → ℂ), (∀ k, c k ≠ 0) → z ∈ mcPts (V.map (ren e)) →
      g' (fun p => c p.1 * z p) = g' z)
    (hgg : ∀ z ∈ mcPts (V.map (ren e)), g' z = g (pull e z)) :
    ptsIntegral (V.map (ren e)) (Fin.elim0 : Fin 0 → ((Σ k, ι' k) → ℂ) → ℝ) g' =
      ptsIntegral V (Fin.elim0 : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ) g := by sorry

alias «CoverDenseAlt».«Rename₂».«ptsIntegral_map» := P2M_CoverDenseAlt_Rename__ptsIntegral_map_b0b604a893c4
