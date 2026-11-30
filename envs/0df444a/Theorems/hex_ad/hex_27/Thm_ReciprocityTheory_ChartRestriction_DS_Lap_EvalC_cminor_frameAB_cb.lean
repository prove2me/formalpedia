-- Prove2me | Theorems.hex_ad.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_frameAB_cb
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_frameAB_cb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:30:11.660306+00:00
-- url     : https://prove2.me/theorems/ad27bbbb-88f3-55b7-8af9-cd896d5c4f4d
-- title:
--   Eval C: cminor frame AB cb
-- statement:
--   The Eval C construction uses the cminor frame AB cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMC.lean#L205-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMC.lean#L205-L233

import Definitions.hex_e5.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_ColAnti
import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰] {n : ℕ}
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰] {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.cminor_frameAB_cb (E : Fin n → Fin n → 𝒰) (hE : GlRelR E) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hAB : A * B = 1) {p : ℕ} (R C : Fin p → Fin n) (x : ℂ) :
    (((p.factorial : ℕ) : ℂ) * ((p.factorial : ℕ) : ℂ)) • cminor (frameAB A B E) R C x =
      ∑ ρ : Fin p → Fin n, ∑ τ : Fin p → Fin n,
        ((A.submatrix R ρ).det * (B.submatrix τ C).det) • cminor E ρ τ x := by sorry
