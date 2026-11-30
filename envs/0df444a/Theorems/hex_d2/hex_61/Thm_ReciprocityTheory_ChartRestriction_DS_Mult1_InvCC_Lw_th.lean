-- Prove2me | Theorems.hex_d2.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Lw_th
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Lw_th
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:51:53.408141+00:00
-- url     : https://prove2.me/theorems/d2618399-0b92-50aa-b526-e88611b4a1f9
-- title:
--   Inv CC: Lw th
-- statement:
--   The Inv CC construction uses the Lw th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L176-L180

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det)
include hE

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Lw_th (u : List (Mat k r)) (f : Mat k r → ℂ) :
    u.foldr LdV (f ∘ th k r γ) = (u.map (gbar k r γ)).foldr RdV f ∘ th k r γ := by sorry
