-- Prove2me | Theorems.hex_b1.hex_fe.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cCoef_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.cCoef_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:21:42.979928+00:00
-- url     : https://prove2.me/theorems/b1feabb7-d531-5966-9f37-918d71d7da2a
-- title:
--   Pf: c Coef eq
-- statement:
--   The Pf construction uses the c Coef eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L164-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L164-L173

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.cCoef_eq (v : X.Pl) (u m : ℕ → X.G.Kf) {j : ℕ} (hj : j ≤ X.mm) (l : ℕ) :
    Formalism.InvariantFactorPaths.G7.cCoef (p : X.G.Kf) (X.G.P.n' v / 2) (univ.filter fun s : Fin (X.G.P.n' v) => ¬ IsOddPos s)
      (univ.filter fun s : Fin (X.G.P.n' v) => IsOddPos s) (fun s a => lamI (X.G.P.lam0 v) s a) (X.w v)
      (fun l => (∏ a ∈ Icc 1 (l - 1), uExt X u a)⁻¹ * m l) (X.G.P.m + 1) X.t X.G.P.r j l =
      X.cl v (mHat u m) j l := by sorry
