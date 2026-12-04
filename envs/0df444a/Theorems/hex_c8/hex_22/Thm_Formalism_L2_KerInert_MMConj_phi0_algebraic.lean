-- Prove2me | Theorems.hex_c8.hex_22.Thm_Formalism_L2_KerInert_MMConj_phi0_algebraic
-- name    : Formalism.L2.KerInert.MMConj.phi0_algebraic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:18.071377+00:00
-- url     : https://prove2.me/theorems/c8226cc6-3ce2-579b-a79e-8080b601060f
-- title:
--   MMConj: phi0 algebraic
-- statement:
--   The MMConj construction uses the phi0 algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMConj.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMConj.lean#L79-L81

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.KerInert.MMConj

theorem Formalism.L2.KerInert.MMConj.phi0_algebraic (D : D7) (x : D.host.E) : D.host.φ₀ x ∈ Qbar := by sorry
