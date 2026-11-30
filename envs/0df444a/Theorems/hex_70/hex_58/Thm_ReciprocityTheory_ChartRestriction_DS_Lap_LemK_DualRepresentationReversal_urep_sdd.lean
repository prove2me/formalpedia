-- Prove2me | Theorems.hex_70.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_urep_sdd
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.urep_sdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:18.281859+00:00
-- url     : https://prove2.me/theorems/7058dda5-f72a-5515-bab5-a27ad6c1086d
-- title:
--   Dual Representation Reversal: urep sdd
-- statement:
--   The Dual Representation Reversal construction uses the urep sdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/RealSmulCj.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/RealSmulCj.lean#L18-L28

import Definitions.hex_9e.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_OfDInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RealSmulCj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
  {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.urep_sdd {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) :
    IsURepOn (UJset (ε ∘ Fin.rev)) (sdd σ) := by sorry
