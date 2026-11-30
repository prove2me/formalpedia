-- Prove2me | Theorems.hex_ba.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_szc_stab_iff
-- name    : ReciprocityTheory.ChartRestriction.DS.szc_stab_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:02:36.106371+00:00
-- url     : https://prove2.me/theorems/bab21e1e-dbaf-5979-aa20-a8e543f6fdd5
-- title:
--   DS: szc stab iff
-- statement:
--   The DS construction uses the szc stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SigZeroCayley.lean#L80-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SigZeroCayley.lean#L80-L91

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Definitions.hex_5e.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayley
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {U V : Matrix (Fin n) (Fin n) ℂ}

theorem ReciprocityTheory.ChartRestriction.DS.szc_stab_iff (hU : U ∈ Formalism.REAL.Kset ε) (hV : V ∈ Formalism.REAL.Kset ε) (hUV : U * V = 1)
    (S' : Submodule ℂ H) :
    Formalism.MainNotions.S.IsKStableOn ε (fun g => σ (U * g * V)) S' ↔ Formalism.MainNotions.S.IsKStableOn ε σ S' := by sorry
