-- Prove2me | Theorems.hex_60.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_dc_ee_nodal
-- name    : ReciprocityTheory.ChartRestriction.DS.dc_ee_nodal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:57.392002+00:00
-- url     : https://prove2.me/theorems/608cd640-b935-5fd4-9ef0-2f1132811633
-- title:
--   DS: dc ee nodal
-- statement:
--   The DS construction uses the dc ee nodal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/Decomp.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/Decomp.lean#L14-L41

import Definitions.hex_75.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Unitarize
import Definitions.hex_5d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompC
import Definitions.hex_d1.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory

theorem ReciprocityTheory.ChartRestriction.DS.dc_ee_nodal (dual : Bool) {lam : Fin n → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hgap : StdGap ε lam) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (hW : ∀ v ∈ genSub E V, ∀ w ∈ genSub E V, MemLp (fun g : Formalism.REAL.UJ ε =>
      ((Real.sqrt (S7.hs (Formalism.MainNotions.S.umat g)) : ℝ) : ℂ) * inner ℂ ((w : D) : H) (σ (Formalism.MainNotions.S.umat g) ((v : D) : H)))
      2 (Formalism.REAL.muG ε)) :
    ∃ B : Finset ℝ, ∀ f ∈ tensSub (genSub E V),
      Polynomial.aeval (eeF dual E) (Lagrange.nodal (dc_cplxPts B) id) f = 0 := by sorry
