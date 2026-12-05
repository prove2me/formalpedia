-- Prove2me | Theorems.hex_d9.hex_66.Thm_Formalism_L2_KerInert_MMOnb_hYY_sum_left
-- name    : Formalism.L2.KerInert.MMOnb.hYY_sum_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:56.623072+00:00
-- url     : https://prove2.me/theorems/d966f0ef-a721-5537-b710-97607ae709d3
-- title:
--   MMOnb: h YY sum left
-- statement:
--   The MMOnb construction uses the h YY sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L30-L35

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}

theorem Formalism.L2.KerInert.MMOnb.hYY_sum_left {N N' : ℕ} {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin N') (Fin N) D.host.E)
    (y : Matrix (Fin N') (Fin N) D.host.E) : hYY D (∑ i ∈ s, f i) y = ∑ i ∈ s, hYY D (f i) y := by sorry
