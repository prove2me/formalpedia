-- Prove2me | Theorems.hex_6b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_opPow_congr
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.opPow_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T17:09:32.016725+00:00
-- url     : https://prove2.me/theorems/6befd26b-8d05-5e89-bc81-d97bba392514
-- title:
--   Dec Inf: op Pow congr
-- statement:
--   The Dec Inf construction uses the op Pow congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/PsiForPosGelfand.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/PsiForPosGelfand.lean#L15-L29

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3b.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Sandwich
import Definitions.hex_79.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PsiPos
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_88.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_PsiForPosGelfand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.opPow_congr {ε : Fin n → Bool} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Fin n → Fin n → (Matrix (Fin n) (Fin n) ℂ → E) → (Matrix (Fin n) (Fin n) ℂ → E))
    (hA : ∀ a b (f f' : Matrix (Fin n) (Fin n) ℂ → E), (∀ g, inUJ ε g → f g = f' g) →
      ∀ g, inUJ ε g → A a b f g = A a b f' g) :
    ∀ (k : ℕ) (a b : Fin n) (f f' : Matrix (Fin n) (Fin n) ℂ → E), (∀ g, inUJ ε g → f g = f' g) →
      ∀ g, inUJ ε g → S7.opPow A k a b f g = S7.opPow A k a b f' g
  := by sorry
