-- Prove2me | Theorems.hex_ab.hex_8f.Thm_Formalism_L2_Ker_I3_JetMomEq_kap_zero_right
-- name    : Formalism.L2.Ker.I3.JetMomEq.kap_zero_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:03.688629+00:00
-- url     : https://prove2.me/theorems/ab8f9c23-8c98-4d19-afa5-447c18dd46ed
-- title:
--   Jet Mom Eq: kap zero right
-- statement:
--   The Jet Mom Eq construction uses the kap zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L90-L91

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

theorem Formalism.L2.Ker.I3.JetMomEq.kap_zero_right (T : Tor D) {N N' : ℕ} (x : VC D N N') : kap D T x 0 = 1 := by sorry
