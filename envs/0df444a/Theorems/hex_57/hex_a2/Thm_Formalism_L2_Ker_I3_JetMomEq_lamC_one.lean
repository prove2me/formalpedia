-- Prove2me | Theorems.hex_57.hex_a2.Thm_Formalism_L2_Ker_I3_JetMomEq_lamC_one
-- name    : Formalism.L2.Ker.I3.JetMomEq.lamC_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:51:04.741053+00:00
-- url     : https://prove2.me/theorems/57a27b68-1f91-522a-9b60-e326e1998525
-- title:
--   Jet Mom Eq: lam C one
-- statement:
--   The Jet Mom Eq construction uses the lam C one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L73-L76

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

theorem Formalism.L2.Ker.I3.JetMomEq.lamC_one (lam : Qbar →+* ℂ_[q]) : lamC lam 1 = 1 := by sorry
