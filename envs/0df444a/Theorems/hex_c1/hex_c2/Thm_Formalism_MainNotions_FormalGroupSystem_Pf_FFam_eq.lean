-- Prove2me | Theorems.hex_c1.hex_c2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_FFam_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.FFam_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:24.394256+00:00
-- url     : https://prove2.me/theorems/c1c26d20-4cb2-5a6b-b7b4-dea65d0b2854
-- title:
--   Pf: FFam eq
-- statement:
--   The Pf construction uses the FFam eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L155-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L155-L162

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.FFam_eq (v : X.Pl) (u m : ℕ → X.G.Kf) {j : ℕ} (hj : j ≤ X.mm) :
    Formalism.InvariantFactorPaths.G7.FFam ((p : X.G.Kf) ^ (X.G.P.n' v / 2)) X.t
      (fun l => (∏ a ∈ Icc 1 (l - 1), uExt X u a)⁻¹ * m l) j = X.FF v (mHat u m) j := by sorry
