-- Prove2me | Theorems.hex_cc.hex_0a.Thm_Formalism_L2_Ker_I3_JetMomEq_moments_of_jetMoments
-- name    : Formalism.L2.Ker.I3.JetMomEq.moments_of_jetMoments
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:32.140672+00:00
-- url     : https://prove2.me/theorems/cc0af84b-611e-51a3-99e0-fe69c345580f
-- title:
--   Jet Mom Eq: moments of jet Moments
-- statement:
--   The Jet Mom Eq construction uses the moments of jet Moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L234-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L234-L237

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ)

theorem Formalism.L2.Ker.I3.JetMomEq.moments_of_jetMoments (h : JetMomT) (hc : IsCurveIdeal D cc) (hd : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : IsChi D χ) :
    B.MomP χ := by sorry
