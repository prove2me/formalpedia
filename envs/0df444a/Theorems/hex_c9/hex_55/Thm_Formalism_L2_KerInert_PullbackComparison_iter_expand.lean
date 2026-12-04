-- Prove2me | Theorems.hex_c9.hex_55.Thm_Formalism_L2_KerInert_PullbackComparison_iter_expand
-- name    : Formalism.L2.KerInert.PullbackComparison.iter_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:30.499333+00:00
-- url     : https://prove2.me/theorems/c95512d9-3fb7-57c7-8836-97b8a8f7ae35
-- title:
--   Pullback Comparison: iter expand
-- statement:
--   The Pullback Comparison construction uses the iter expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L24-L32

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

theorem Formalism.L2.KerInert.PullbackComparison.iter_expand (G : VC D N N' → ℂ) (n : ℕ) (z : VC D N N') :
    iteratedFDeriv ℂ n G 0 (fun _ => z) =
      ∑ κ : Fin n → D.what₂.Tau × Fin N' × Fin N,
        (∏ j, cz D z (κ j)) * iteratedFDeriv ℂ n G 0 (fun j => coordV D (κ j)) := by sorry
