-- Prove2me | Theorems.hex_ba.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tMapD_Eword
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.tMapD_Eword
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:35:01.229148+00:00
-- url     : https://prove2.me/theorems/badb0c77-e7ea-5743-a2f8-fbe71bbfc4af
-- title:
--   TDAux: t Map D Eword
-- statement:
--   The TDAux construction uses the t Map D Eword property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/FrobTranslateLe.lean#L194-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/FrobTranslateLe.lean#L194-L205

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.tMapD_Eword {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
    {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hE : IsDerivedOn ε σ D E) {x₀ : Mat k r}
    (hx₀ : Formalism.REAL.inUJ ε x₀) (x₁ : Fin (2 * r + k + 1) → ℂ) (w : H) (f : Fin (2 * r + k + 1) → D) :
    ∀ (wd : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) (g : Mat k r), Formalism.REAL.inUJ ε g →
      Formalism.REAL.Eword ε wd (tMapD σ x₁ x₀ w (fun c => (f c : H))) g =
        tMapD σ x₁ x₀ w (fun c => ((Fw E wd f c : D) : H)) g
  := by sorry
