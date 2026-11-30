-- Prove2me | Theorems.hex_4e.hex_63.Thm_P2M_Formalism_L2_Pj_toE_nonneg__8ae25d4959a1
-- name    : P2M_Formalism_L2_Pj_toE_nonneg__8ae25d4959a1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:47.146699+00:00
-- url     : https://prove2.me/theorems/4e630ddb-9da0-5015-84ce-85a62799d0e6
-- title:
--   P2 M Formalism L2 Pj to E nonneg  8ae25d4959a1: P2 M Formalism L2 Pj to E nonneg  8ae25d4959a1
-- statement:
--   The P2 M Formalism L2 Pj to E nonneg  8ae25d4959a1 construction uses the P2 M Formalism L2 Pj to E nonneg  8ae25d4959a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftModelPf.lean#L25-L31

import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftUnit
import Definitions.hex_39.hex_3a.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftInSt
import Definitions.hex_29.hex_d1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelSt
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset

theorem P2M_Formalism_L2_Pj_toE_nonneg__8ae25d4959a1 {w : WithTop ℤ} (h : 0 ≤ w) : 0 ≤ toE w := by sorry

alias «Formalism».«L2».«Pj».«toE_nonneg'» := P2M_Formalism_L2_Pj_toE_nonneg__8ae25d4959a1
