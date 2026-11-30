-- Prove2me | Theorems.hex_7f.hex_f3.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_dualW
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_dualW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:29.725632+00:00
-- url     : https://prove2.me/theorems/7ff37845-46ce-5b18-97ba-325a4511be5a
-- title:
--   Pf: cc dual W
-- statement:
--   The Pf construction uses the cc dual W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L191-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L191-L204

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.flipOneThree.Pf.cc_dualW {n' m : ℕ} (TT : Finset (Fin n')) (X : Fin n' → Fin (m + 1) → ℤ) (c : ℤ)
    (h : ∀ s ∈ TT, X s 0 = c ∧ X s (Fin.last m) = -c) (h0 : ∀ s, s ∉ TT → X s = 0) :
    (∀ s ∈ TT, dualW X s 0 = c ∧ dualW X s (Fin.last m) = -c) ∧ (∀ s, s ∉ TT → dualW X s = 0) := by sorry
