-- Prove2me | Theorems.hex_60.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_swB_isFdeg_push
-- name    : ReciprocityTheory.ChartRestriction.DS.swB_isFdeg_push
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T17:07:20.277362+00:00
-- url     : https://prove2.me/theorems/607d8f6a-aa44-5819-bcb4-a0df8350749a
-- title:
--   DS: sw B is Fdeg push
-- statement:
--   The DS construction uses the sw B is Fdeg push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/SandwichA.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/SandwichA.lean#L75-L82

import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CcARatioZero
import Definitions.hex_fd.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Weighted
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_79.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PsiPos
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_78.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Integr
import Definitions.hex_cf.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandG
import Definitions.hex_0c.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMExpFormula
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_7f.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_SandwichA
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.swB_isFdeg_push {ε : Fin n → Bool} {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] {τA : Matrix (Fin n) (Fin n) ℂ → (A →L[ℂ] A)}
    {τB : Matrix (Fin n) (Fin n) ℂ → (B →L[ℂ] B)} (U : A ≃ₗᵢ[ℂ] B)
    (hU : ∀ g ∈ Formalism.MainNotions.S.UJset ε, ∀ x : A, U (τA g x) = τB g (U x)) {ν : Measure (Formalism.REAL.UJ ε)} {d : ℝ}
    (hd : Formalism.MainNotions.S.IsFdeg ν τA d) : Formalism.MainNotions.S.IsFdeg ν τB d := by sorry
