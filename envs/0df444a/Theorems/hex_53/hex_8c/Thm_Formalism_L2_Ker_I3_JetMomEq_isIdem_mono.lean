-- Prove2me | Theorems.hex_53.hex_8c.Thm_Formalism_L2_Ker_I3_JetMomEq_isIdem_mono
-- name    : Formalism.L2.Ker.I3.JetMomEq.isIdem_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:27:23.849387+00:00
-- url     : https://prove2.me/theorems/538c800c-1958-4c99-ab17-175e197aae4e
-- title:
--   Jet Mom Eq: is Idem mono
-- statement:
--   The Jet Mom Eq construction uses the is Idem mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L81-L85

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
variable {D : D7} {q : ℕ} [Fact q.Prime]

theorem Formalism.L2.Ker.I3.JetMomEq.isIdem_mono (lam : Qbar →+* ℂ_[q]) {m m' : ℕ} (ε : 𝓞 D.host.K) (h : IsIdem D lam m ε) (hm : m' ≤ m) :
    IsIdem D lam m' ε := by sorry
