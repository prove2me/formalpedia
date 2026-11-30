-- Prove2me | Theorems.hex_98.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_coef_continuousOn_le_one
-- name    : ReciprocityTheory.ChartRestriction.DS.coef_continuousOn_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:44:37.236916+00:00
-- url     : https://prove2.me/theorems/98f395b3-6d37-522f-97f5-9ebb721b64bf
-- title:
--   DS: coef continuous On le one
-- statement:
--   The DS construction uses the coef continuous On le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefDec.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefDec.lean#L16-L24

import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_ba.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefDec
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : Fin n → Bool} {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.coef_continuousOn_le_one (hDS : Formalism.MainNotions.S.IsDS ε lam σ) {w : H}
    (hw : Formalism.MainNotions.S.IsLowUnit ε lam σ w) :
    ContinuousOn (fun g => ⟪w, σ g w⟫_ℂ) {g | inUJ ε g} ∧ ∀ g, inUJ ε g → ‖⟪w, σ g w⟫_ℂ‖ ≤ 1 := by sorry
