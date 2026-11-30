-- Prove2me | Theorems.hex_d6.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_comm
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:51:55.261121+00:00
-- url     : https://prove2.me/theorems/d602b41c-930e-5474-9382-99ba640d3a07
-- title:
--   Inv CC: comm
-- statement:
--   The Inv CC construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L74-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L74-L87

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.comm (p q : List (Mat k r)) (hp : ∀ X ∈ p, inLie k r X) (hq : ∀ X ∈ q, inLie k r X)
    (f : Mat k r → ℂ) (hf : CkOn ((p.length + q.length : ℕ) : ℕ∞) (GV k r) f) :
    ∀ g ∈ GV k r, p.foldr RdV (q.foldr LdV f) g = q.foldr LdV (p.foldr RdV f) g := by sorry
