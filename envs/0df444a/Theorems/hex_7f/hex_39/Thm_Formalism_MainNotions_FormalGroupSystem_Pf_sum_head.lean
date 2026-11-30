-- Prove2me | Theorems.hex_7f.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sum_head
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sum_head
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:35.2825+00:00
-- url     : https://prove2.me/theorems/7f391caf-7ae4-513a-9abb-f028eff200cc
-- title:
--   Pf: sum head
-- statement:
--   The Pf construction uses the sum head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L21-L39

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sum_head (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (s : Fin n') (r : ℕ) (hr : r ≤ k1 + 1) :
    ∑ i : Fin (k1 + 1) with i.val < r, lam0 s i = ∑ a ∈ Icc 1 r, lamI lam0 s a := by sorry
