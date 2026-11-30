-- Prove2me | Theorems.hex_c0.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TransM_eq_Qm
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TransM.eq_Qm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:34.336437+00:00
-- url     : https://prove2.me/theorems/c048601d-f988-586a-86c6-f960a1fbc05a
-- title:
--   Trans M: eq Qm
-- statement:
--   The Trans M construction uses the eq Qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JTransMB.lean#L190-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JTransMB.lean#L190-L212

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_44.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JTransMB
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
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.TransM
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TransM.eq_Qm (x : Mat k r) (hx : x ∈ UH (Hpk k r))
    (he : ∀ a : Fin r, x *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ x *ᵥ bvec (esI k r a) = bvec (esI k r a))
    (hl : x *ᵥ bvec (wI k r (Fin.last k)) = bvec (wI k r (Fin.last k))) :
    x = Qm (x.submatrix Subtype.val Subtype.val) 1 := by sorry
