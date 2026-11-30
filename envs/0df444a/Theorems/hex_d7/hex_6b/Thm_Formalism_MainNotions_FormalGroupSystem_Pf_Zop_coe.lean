-- Prove2me | Theorems.hex_d7.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Zop_coe
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Zop_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:21:46.574606+00:00
-- url     : https://prove2.me/theorems/d76bd09c-84a7-5f4c-bf32-968263c9fa0f
-- title:
--   Pf: Zop coe
-- statement:
--   The Pf construction uses the Zop coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L175-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L175-L186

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Zop_coe (hT : RestTmFQ X) (v : X.Pl) (u m : ℕ → X.G.Kf) {j : ℕ} (hj : j ≤ X.mm) (G : X.FQ j) :
    ((Formalism.InvariantFactorPaths.G7.Zop (p : X.G.Kf) (X.G.P.n' v / 2) (univ.filter fun s : Fin (X.G.P.n' v) => ¬ IsOddPos s)
      (univ.filter fun s : Fin (X.G.P.n' v) => IsOddPos s) (fun s a => lamI (X.G.P.lam0 v) s a) (X.w v)
      (fun l => (∏ a ∈ Icc 1 (l - 1), uExt X u a)⁻¹ * m l) (X.G.P.m + 1) X.t X.G.P.r j
      (fun i => ((∏ a ∈ Icc 1 j, uExt X u a) ^ i)⁻¹ • TmR X hT v j i) G : X.FQ j) : X.Fm j) =
      X.Zop v u (mHat u m) j G.1 := by sorry
