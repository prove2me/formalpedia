-- Prove2me | Theorems.hex_68.hex_03.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Ci
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Ci
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:20:47.591199+00:00
-- url     : https://prove2.me/theorems/680324ca-4a32-53b9-b402-4d9d6134223c
-- title:
--   Pf: Ci
-- statement:
--   The Pf construction uses the Ci property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L195-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L195-L269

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Ci (hT : RestTmFQ X) (h3b : ∀ j < X.mm, ∀ F ∈ X.FQ j, X.Kz j F ∈ X.FQ (j + 1)) (v : X.Pl)
    (u m : ℕ → X.G.Kf) (hu : ∀ l ∈ Icc 1 X.mm, u l ≠ 0)
    (H : ∀ j < X.mm, ∀ i : ℕ, ∀ F ∈ X.FQ j, X.ecal v i (j + 1) (X.Kz j F) =
      (u (j + 1) ^ i) • X.Kz j (∑ l ∈ range (i + 1),
        (MvPolynomial.eval (fun x : Fin (X.t + 1) => m (j + 1) * X.qh v x.val)
          (MvPolynomial.esymm (Fin (X.t + 1)) X.G.Kf l)) • X.ecal v (i - l) j F)) :
    ∀ j < X.mm, ∀ F ∈ X.FQ 0, X.Zop v u (mHat u m) (j + 1) (X.chainK (j + 1) F) =
      ((p : X.G.Kf) ^ (PrZ X.t X.G.P.r (X.G.P.lam0 v) (X.w v) (j + 1))) • X.chainK (j + 1) (X.yv v F) := by sorry
