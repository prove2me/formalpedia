-- Prove2me | Theorems.hex_75.hex_00.Thm_Formalism_L2_KerInert_MMOnb_qMat_col
-- name    : Formalism.L2.KerInert.MMOnb.qMat_col
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:55.874579+00:00
-- url     : https://prove2.me/theorems/750038f9-261f-501f-97df-6dfcba1c84be
-- title:
--   MMOnb: q Mat col
-- statement:
--   The MMOnb construction uses the q Mat col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L205-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L205-L207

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

theorem Formalism.L2.KerInert.MMOnb.qMat_col (a b c d : ℤ) (j j' : Fin 4) :
    ∑ k, qMat a b c d k j * qMat a b c d k j' = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * if j = j' then 1 else 0 := by sorry
