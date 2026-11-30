-- Prove2me | Theorems.hex_bd.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmE_eab_tmap
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.tmE_eab_tmap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:19:49.952405+00:00
-- url     : https://prove2.me/theorems/bd791189-3f01-5664-beb8-cdec84ad75f5
-- title:
--   Lap: tm E eab tmap
-- statement:
--   The Lap construction uses the tm E eab tmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TmETmapSmooth.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TmETmapSmooth.lean#L34-L52

import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
import Definitions.hex_8c.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_GapNeed
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_28.hex_c0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmETmapSmooth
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
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.tmE_eab_tmap (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {x₀ : Mat k r}
    (hx₀ : x₀ ∈ UJset ε) (x₁ : Fin (2 * r + k + 1) → ℂ) (w : H) (f : Fin (2 * r + k + 1) → D)
    (hsm : ∀ c, Formalism.REAL.SmoothOnG ε (coefX σ x₀ w ((f c : D) : H))) (a b : Fin (2 * r + k + 1))
    {g : Mat k r} (hg : g ∈ UJset ε) :
    Formalism.REAL.Eab ε a b (tMap ε σ x₁ x₀ w (fun c => ((f c : D) : H))) g =
      tMap ε σ x₁ x₀ w (fun c => ((LemK.tensV E a b f c : D) : H)) g := by sorry
