-- Prove2me | Theorems.hex_71.hex_5b.Thm_Formalism_L2_DIV_absNorm_eq_of_res
-- name    : Formalism.L2.DIV.absNorm_eq_of_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:57:14.350156+00:00
-- url     : https://prove2.me/theorems/715bb382-cdd1-53cf-b2d6-422866fb360f
-- title:
--   DIV: abs Norm eq of res
-- statement:
--   The DIV construction uses the abs Norm eq of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L49-L50

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7)

theorem Formalism.L2.DIV.absNorm_eq_of_res {PP : Pl D.host.E} {n : ℕ} (r : kP PP ≃+* ZMod n) [NeZero n] : Ideal.absNorm PP.asIdeal = n := by sorry
