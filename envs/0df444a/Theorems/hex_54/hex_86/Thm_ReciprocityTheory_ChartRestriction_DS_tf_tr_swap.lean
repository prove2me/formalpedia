-- Prove2me | Theorems.hex_54.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_tf_tr_swap
-- name    : ReciprocityTheory.ChartRestriction.DS.tf_tr_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:56:28.724345+00:00
-- url     : https://prove2.me/theorems/54863cf9-c119-5a05-a731-9455197d1630
-- title:
--   DS: tf tr swap
-- statement:
--   The DS construction uses the tf tr swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L20-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean#L20-L66

import Definitions.hex_53.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaB
import Definitions.hex_44.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaD
import Definitions.hex_d7.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaE
import Definitions.hex_ca.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaG
import Definitions.hex_5f.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaF
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G} [μ.IsInvInvariant]

theorem ReciprocityTheory.ChartRestriction.DS.tf_tr_swap (ρ : G → (PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ) →L[ℂ] PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ)))
    (hadj : ∀ g x y, inner ℂ (ρ g x) y = inner ℂ x (ρ g⁻¹ y))
    (J : PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ) →L[ℂ] PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ)) (s : Fin n → ℝ)
    (hJ : ∀ x c, J x c = (s c : ℂ) • x c) (hρJ : ∀ g x, ρ g (J x) = J (ρ g x))
    (HP : Submodule ℂ (PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))) [HP.HasOrthogonalProjection]
    (hst : ∀ g, ∀ v ∈ HP, ρ g v ∈ HP) (d : ℝ) (u w : Fin n → PiLp 2 (fun _ : Fin n => Lp ℂ 2 μ))
    (hu : ∀ c, u c ∈ HP) (hw : ∀ c, w c = (d : ℂ) • HP.starProjection (J (u c)))
    (hrep : ∀ v ∈ HP, ∀ c, ((v c : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun g => inner ℂ (w c) (ρ g v))
    (c c' : Fin n) :
    inner ℂ (u c c') (w c c') = starRingEnd ℂ (inner ℂ (u c' c) (w c' c)) := by sorry
