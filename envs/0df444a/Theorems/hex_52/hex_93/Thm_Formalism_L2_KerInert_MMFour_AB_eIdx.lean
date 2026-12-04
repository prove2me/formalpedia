-- Prove2me | Theorems.hex_52.hex_93.Thm_Formalism_L2_KerInert_MMFour_AB_eIdx
-- name    : Formalism.L2.KerInert.MMFour.AB_eIdx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:44.903886+00:00
-- url     : https://prove2.me/theorems/5293f9c3-1335-50b3-91ce-6f0b942034d3
-- title:
--   MMFour: AB e Idx
-- statement:
--   The MMFour construction uses the AB e Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L18-L20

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

theorem Formalism.L2.KerInert.MMFour.AB_eIdx (A : Matrix (Fin r) (Fin r) R) (P P' : Fin n' × Fin n) (x y : Fin r) :
    AB (n' := n') (n := n) A (eIdx n' n r (P, x)) (eIdx n' n r (P', y)) = if P = P' then A x y else 0 := by sorry
