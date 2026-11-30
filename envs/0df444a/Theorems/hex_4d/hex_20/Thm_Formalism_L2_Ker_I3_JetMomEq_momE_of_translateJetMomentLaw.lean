-- Prove2me | Theorems.hex_4d.hex_20.Thm_Formalism_L2_Ker_I3_JetMomEq_momE_of_translateJetMomentLaw
-- name    : Formalism.L2.Ker.I3.JetMomEq.momE_of_translateJetMomentLaw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:27:34.361884+00:00
-- url     : https://prove2.me/theorems/4d2091d9-897b-489c-b7f8-f242351e4da2
-- title:
--   Jet Mom Eq: mom E of translate Jet Moment Law
-- statement:
--   The Jet Mom Eq construction uses the mom E of translate Jet Moment Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L153-L157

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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q]) {N N' r : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
  (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (μ : Meas q r)

theorem Formalism.L2.Ker.I3.JetMomEq.momE_of_translateJetMomentLaw (h : TranslateJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ) : MomE B χ lam Ω L L' b μ := by sorry
