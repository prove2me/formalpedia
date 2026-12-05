-- Prove2me | Theorems.hex_4f.hex_e3.Thm_Formalism_L2_KerInert_one_theta_orthonormal
-- name    : Formalism.L2.KerInert.one_theta_orthonormal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:23:19.505849+00:00
-- url     : https://prove2.me/theorems/4fe30cc3-64b5-5437-8abd-5e6245e0a459
-- title:
--   Ker Inert: one theta orthonormal
-- statement:
--   The Ker Inert construction uses the one theta orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L1268-L1268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L1268-L1268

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
open Formalism Formalism.L2 Formalism.L2.KerInert

theorem Formalism.L2.KerInert.one_theta_orthonormal : OneCopyOrth := by sorry
