-- Prove2me | Theorems.hex_c5.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_uniq_psi
-- name    : ReciprocityTheory.ChartRestriction.DS.uniq_psi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:04:21.7541+00:00
-- url     : https://prove2.me/theorems/c501ebe1-531b-5039-85a1-be7e8af32fdc
-- title:
--   DS: uniq psi
-- statement:
--   The DS construction uses the uniq psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SigLamEquivData.lean#L183-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SigLamEquivData.lean#L183-L223

import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Definitions.hex_12.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PuniqSmoothAddSmul
import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}

theorem ReciprocityTheory.ChartRestriction.DS.uniq_psi (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) (F : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (hFs : S7.SmoothOnGV ε F)
    (hF2 : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    (hFK : ∀ (k₁ k₂ : S7.KG ε) (g : Matrix (Fin n) (Fin n) ℂ), inUJ ε g →
      F (S7.toMK k₁ * g * S7.toMK k₂) = T.op k₁ * F g * T.op k₂)
    (hFc : ∀ g, inUJ ε g → S7.casimirV ε F g = ((casVal lam : ℝ) : ℂ) • F g) :
    ∃ c : ℂ, ∀ g ∈ UJset ε, F g = c • Ψ g := by sorry
