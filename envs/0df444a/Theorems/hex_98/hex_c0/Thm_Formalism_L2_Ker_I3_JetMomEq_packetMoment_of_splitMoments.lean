-- Prove2me | Theorems.hex_98.hex_c0.Thm_Formalism_L2_Ker_I3_JetMomEq_packetMoment_of_splitMoments
-- name    : Formalism.L2.Ker.I3.JetMomEq.packetMoment_of_splitMoments
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:28:02.3214+00:00
-- url     : https://prove2.me/theorems/98c03ce5-8bb1-4439-b4bc-3bbaeb02484b
-- title:
--   Jet Mom Eq: packet Moment of split Moments
-- statement:
--   The Jet Mom Eq construction uses the packet Moment of split Moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L215-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L215-L223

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

theorem Formalism.L2.Ker.I3.JetMomEq.packetMoment_of_splitMoments
    (h : ∀ (q : ℕ) [Fact q.Prime], JetMomA.SplitK D q → Nat.Coprime (Ideal.absNorm cc) q →
      ∀ lam : Qbar →+* ℂ_[q], MomSplit D cc δ B χ q lam) :
    mom22 D cc δ (B.eNat χ) := by sorry
