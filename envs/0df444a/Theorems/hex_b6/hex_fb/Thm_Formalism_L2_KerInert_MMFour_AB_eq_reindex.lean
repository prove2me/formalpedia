-- Prove2me | Theorems.hex_b6.hex_fb.Thm_Formalism_L2_KerInert_MMFour_AB_eq_reindex
-- name    : Formalism.L2.KerInert.MMFour.AB_eq_reindex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:58.40278+00:00
-- url     : https://prove2.me/theorems/b6fb4b08-978e-5a75-8717-71e7e851ca67
-- title:
--   MMFour: AB eq reindex
-- statement:
--   The MMFour construction uses the AB eq reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L25-L32

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
variable {n n' r : ℕ} {R : Type*} [CommRing R]

theorem Formalism.L2.KerInert.MMFour.AB_eq_reindex (A : Matrix (Fin r) (Fin r) R) :
    AB (n' := n') (n := n) A =
      Matrix.reindex (eSw n' n r) (eSw n' n r) (Matrix.blockDiagonal fun _ : Fin n' × Fin n => A) := by sorry
