-- Prove2me | Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_kStable
-- name    : ReciprocityTheory.ChartRestriction.DS.datumV_kStable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:50:01.811128+00:00
-- url     : https://prove2.me/theorems/9d88721e-0521-520a-b3aa-e0d68379b91d
-- title:
--   DS: datum V k Stable
-- statement:
--   The DS construction uses the datum V k Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean#L190-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean#L190-L210

import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_c6.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_SingleMulJmComm
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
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
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
variable {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}

theorem ReciprocityTheory.ChartRestriction.DS.datumV_kStable (hP : IsPsiFor ε lam T Ψ) (v₀ : T.V) :
    ∀ k ∈ Kset ε, ∀ v ∈ datumV ε Ψ v₀, ∃ w ∈ datumV ε Ψ v₀, (w : L2 ε) = rreg ε k v := by sorry
