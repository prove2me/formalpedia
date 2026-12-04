-- Prove2me | Theorems.hex_93.hex_20.Thm_P2M_Formalism_L2_KerInert_PullbackComparison_eval_aeval__68f2d57ec05f
-- name    : P2M_Formalism_L2_KerInert_PullbackComparison_eval_aeval__68f2d57ec05f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:50.438523+00:00
-- url     : https://prove2.me/theorems/9320c742-7457-5494-a355-d2580de5225d
-- title:
--   P2 M Formalism L2 Ker Inert Pullback Comparison eval aeval  68f2d57ec05f: P2 M Formalism L2 Ker Inert Pullback Comparison eval aeval  68f2d57ec05f
-- statement:
--   The P2 M Formalism L2 Ker Inert Pullback Comparison eval aeval  68f2d57ec05f construction uses the P2 M Formalism L2 Ker Inert Pullback Comparison eval aeval  68f2d57ec05f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L150-L155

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

theorem P2M_Formalism_L2_KerInert_PullbackComparison_eval_aeval__68f2d57ec05f {ι : Type*} (x : ι → ℂ) (ℓ : ι → MvPolynomial ι ℂ) (P : MvPolynomial ι ℂ) :
    eval x (aeval ℓ P) = eval (fun s => eval x (ℓ s)) P := by sorry

alias «Formalism».«L2».«KerInert».«PullbackComparison».«eval_aeval'» := P2M_Formalism_L2_KerInert_PullbackComparison_eval_aeval__68f2d57ec05f
