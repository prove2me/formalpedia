-- Prove2me | Theorems.hex_cc.hex_9a.Thm_P2M_CoverDenseAlt_Rename__recR_map_c3510e77ff67
-- name    : P2M_CoverDenseAlt_Rename__recR_map_c3510e77ff67
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:54:49.230067+00:00
-- url     : https://prove2.me/theorems/cc9a7582-70e5-4d6c-8071-56cbba0d70a7
-- title:
--   P2 M Cover Dense Alt Rename  rec R map c3510e77ff67: P2 M Cover Dense Alt Rename  rec R map c3510e77ff67
-- statement:
--   The P2 M Cover Dense Alt Rename  rec R map c3510e77ff67 construction uses the P2 M Cover Dense Alt Rename  rec R map c3510e77ff67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L240-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L240-L272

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

theorem P2M_CoverDenseAlt_Rename__recR_map_c3510e77ff67 [Nonempty K] (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
    (I' : Ideal (MRing ι') → (n : ℕ) → (Fin n → HermLine ι') → ℝ)
    (W : Ideal (MRing ι)) (hW : IsMultiHomogIdeal W) (hfin : Finite (projPts W))
    (A : HermLine ι) (A' : HermLine ι') (s : MRing ι)
    (hinv : ∀ (c : K → ℂ) (z : (Σ k, ι' k) → ℂ), (∀ k, c k ≠ 0) → z ∈ mcPts (W.map (ren e)) →
      logNorm A' (ren e s) (fun p => c p.1 * z p) = logNorm A' (ren e s) z)
    (hA : ∀ z, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → A'.h z = A.h (pull e z))
    (hvert : ∀ V ∈ divSupp (W.map (ren e)) (ren e s), ¬ IsHorizontal V)
    (hc : ∀ V ∈ divSupp (W.map (ren e)) (ren e s), ∀ c c' : ∀ k, ι' k, (∀ k, (X ⟨k, c k⟩ : MRing ι') ∉ V) →
      (∀ k, (X ⟨k, c' k⟩ : MRing ι') ∉ V) → Nonempty ((MRing ι' ⧸ chartId V c) ≃+* (MRing ι' ⧸ chartId V c'))) :
    recR I' (W.map (ren e)) (Fin.elim0 : Fin 0 → HermLine ι') A' (ren e s) =
      recR I W (Fin.elim0 : Fin 0 → HermLine ι) A s := by sorry

alias «CoverDenseAlt».«Rename₂».«recR_map» := P2M_CoverDenseAlt_Rename__recR_map_c3510e77ff67
