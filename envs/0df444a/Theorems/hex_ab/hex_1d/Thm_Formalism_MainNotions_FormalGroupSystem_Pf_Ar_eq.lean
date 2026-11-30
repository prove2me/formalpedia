-- Prove2me | Theorems.hex_ab.hex_1d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Ar_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Ar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:20:38.591549+00:00
-- url     : https://prove2.me/theorems/ab1d7078-bf2c-52a2-b514-ae52acf16b55
-- title:
--   Pf: Ar eq
-- statement:
--   The Pf construction uses the Ar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L65-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L65-L83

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Ar_eq (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (r : ℕ) (hr : r ≤ k1 + 1) :
    Ar r lam0 = Formalism.InvariantFactorPaths.G7.ArZ (univ.filter fun s : Fin n' => ¬ IsOddPos s)
      (univ.filter fun s : Fin n' => IsOddPos s) (fun s a => lamI lam0 s a) (k1 + 1) r := by sorry
