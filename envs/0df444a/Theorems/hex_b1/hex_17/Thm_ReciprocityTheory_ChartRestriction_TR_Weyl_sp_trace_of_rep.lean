-- Prove2me | Theorems.hex_b1.hex_17.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_trace_of_rep
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.sp_trace_of_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:03:56.467685+00:00
-- url     : https://prove2.me/theorems/b1174dc9-aa34-4351-be40-0c7474fceb99
-- title:
--   Weyl: sp trace of rep
-- statement:
--   The Weyl construction uses the sp trace of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitD.lean#L33-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitD.lean#L33-L65

import Definitions.hex_60.hex_9d.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitB
import Definitions.hex_de.hex_39.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitC
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.sp_trace_of_rep {Λ' : Fin n → ℝ} (T : KType ε Λ') (R : KRep ε) (x : R.V) (hx : x ≠ 0)
    (hxw : Formalism.REAL.KHighest ε R.units Λ' x)
    (huniq : ∀ (μ : Fin n → ℝ) (y : R.V), y ≠ 0 → Formalism.REAL.KHighest ε R.units μ y → ∃ c : ℂ, y = c • x)
    (k : KG ε) :
    LinearMap.trace ℂ T.V (T.op k : T.V →ₗ[ℂ] T.V) = LinearMap.trace ℂ R.V (R.op k : R.V →ₗ[ℂ] R.V) := by sorry
