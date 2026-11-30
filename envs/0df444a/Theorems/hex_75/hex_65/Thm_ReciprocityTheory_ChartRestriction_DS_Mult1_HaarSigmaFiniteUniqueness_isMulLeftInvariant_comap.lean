-- Prove2me | Theorems.hex_75.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_isMulLeftInvariant_comap
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.isMulLeftInvariant_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:49:35.675907+00:00
-- url     : https://prove2.me/theorems/7565a021-1e44-534a-bdb7-50da9031c84d
-- title:
--   Haar Sigma Finite Uniqueness: is Mul Left Invariant comap
-- statement:
--   The Haar Sigma Finite Uniqueness construction uses the is Mul Left Invariant comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JHaarSFA.lean#L151-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JHaarSFA.lean#L151-L168

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_fe.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSFA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {U : Set (Mat k r)} [hU : Fact (IsClosedSubgroup U)]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.isMulLeftInvariant_comap (μ : Measure (Mt k r)) (hc : μ (Aset U)ᶜ = 0)
    (hl : ∀ a ∈ U, μ.map (lmulM a) = μ) :
    (μ.comap (Subtype.val : Aset U → Mt k r)).IsMulLeftInvariant := by sorry
