-- Prove2me | Theorems.hex_c6.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_foldS
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.foldS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:45:10.227695+00:00
-- url     : https://prove2.me/theorems/c601b717-28f8-5203-8b78-f0c9837ba841
-- title:
--   Fold: fold S
-- statement:
--   The Fold construction uses the fold S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MeasurableBetGm.lean#L259-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MeasurableBetGm.lean#L259-L287

import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CutFold
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Fold.foldS (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) :
    ∃ b : Mt k r → ℝ, Measurable b ∧ (∀ x, 0 ≤ b x) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : Mt k r → E),
        Integrable φ D.μG →
        Integrable (fun p : (Mt k r × Mt k r) × Mt k r => b p.2 • φ (Fm p.1 p.2)) ((D.μW.prod D.μN).prod D.μG) ∧
          ∫ x, φ x ∂D.μG = ∫ x, b x • ∫ p, φ (Fm p x) ∂(D.μW.prod D.μN) ∂D.μG := by sorry
