-- Prove2me | Theorems.hex_52.hex_08.Thm_Formalism_L2_KerInert_MMOnb_hYY_bq
-- name    : Formalism.L2.KerInert.MMOnb.hYY_bq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:31.234262+00:00
-- url     : https://prove2.me/theorems/5208ad18-0316-5b31-8ea7-f5acd5068e1f
-- title:
--   MMOnb: h YY bq
-- statement:
--   The MMOnb construction uses the h YY bq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L218-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L218-L237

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

theorem Formalism.L2.KerInert.MMOnb.hYY_bq {m : ℕ} (e : Fin m → Matrix (Fin 1) (Fin 1) D.host.E) (n : Fin m → ℕ)
    (Q : Fin m → Matrix (Fin 4) (Fin 4) ℤ) (ik jl : Fin m × Fin 4) :
    hYY D (bq e n Q ik) (bq e n Q jl) =
      (((∑ j, (Q ik.1 ik.2 j : ℚ) * (Q jl.1 jl.2 j : ℚ)) / ((n ik.1 : ℚ) * (n jl.1 : ℚ)) : ℚ) : D.host.K) *
        hYY D (e ik.1) (e jl.1) := by sorry
