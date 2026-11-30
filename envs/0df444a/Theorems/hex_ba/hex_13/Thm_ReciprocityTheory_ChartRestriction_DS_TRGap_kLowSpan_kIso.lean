-- Prove2me | Theorems.hex_ba.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kLowSpan_kIso
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.kLowSpan_kIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:38.057519+00:00
-- url     : https://prove2.me/theorems/ba1304f9-b842-5528-b71f-5e8e633a6af8
-- title:
--   TRGap: k Low Span k Iso
-- statement:
--   The TRGap construction uses the k Low Span k Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/CompactLoweringSpanDiagStable.lean#L108-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/CompactLoweringSpanDiagStable.lean#L108-L213

import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_3e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_self_mem_kLowSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.kLowSpan_kIso {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {F : Fin n → Fin n → Module.End ℂ M} (hR : Formalism.REAL.KRel ε F) (hU : Formalism.REAL.KUnit ε F)
    {γ : Fin n → ℝ} {z : M} (hz : IsKHWVec ε F γ z) (hz0 : z ≠ 0)
    (hfin : FiniteDimensional ℂ (kLowSpan ε F z)) (T : S7.KType ε γ) :
    IsKStableSub ε F (kLowSpan ε F z) ∧
      ∃ φ : kLowSpan ε F z ≃ₗ[ℂ] T.V,
        (∀ a b, ε a = ε b → ∀ v w : kLowSpan ε F z, (w : M) = F a b v →
          φ w = T.dτ (Matrix.single a b 1) (φ v)) ∧
        φ ⟨z, self_mem_kLowSpan (ε := ε) (E := F) z⟩ = T.w := by sorry
