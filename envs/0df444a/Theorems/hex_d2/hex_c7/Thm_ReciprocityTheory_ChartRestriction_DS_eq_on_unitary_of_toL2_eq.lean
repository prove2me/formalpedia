-- Prove2me | Theorems.hex_d2.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_eq_on_unitary_of_toL2_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.eq_on_unitary_of_toL2_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:29:18.501392+00:00
-- url     : https://prove2.me/theorems/d2c7a18a-c379-5f46-8c0b-b01df53eb727
-- title:
--   DS: eq on unitary of to L2 eq
-- statement:
--   The DS construction uses the eq on unitary of to L2 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean#L154-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean#L154-L173

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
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
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.eq_on_unitary_of_toL2_eq (ε : Fin n → Bool) {F G : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hFc : ContinuousOn F (UJset ε)) (hGc : ContinuousOn G (UJset ε))
    (hF : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    (hG : MemLp (fun g : Formalism.REAL.UJ ε => G (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    (h : toL2 ε F = toL2 ε G) : ∀ g ∈ UJset ε, F g = G g := by sorry
