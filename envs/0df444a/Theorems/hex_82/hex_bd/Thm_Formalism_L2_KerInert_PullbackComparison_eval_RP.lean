-- Prove2me | Theorems.hex_82.hex_bd.Thm_Formalism_L2_KerInert_PullbackComparison_eval_RP
-- name    : Formalism.L2.KerInert.PullbackComparison.eval_RP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:48:01.51959+00:00
-- url     : https://prove2.me/theorems/82bd9d4f-b9f9-5883-af62-ac4da6059a7a
-- title:
--   Pullback Comparison: eval RP
-- statement:
--   The Pullback Comparison construction uses the eval RP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L100-L104

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.eval_RP (G : VC D N N' → ℂ) (n : ℕ) (z : VC D N N') :
    eval (cz D z) (RP D G n) = iteratedFDeriv ℂ n G 0 (fun _ => z) := by sorry
