-- Prove2me | Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
-- name    : Formalism.L2.S.ptEquiv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:23:54.747035+00:00
-- url     : https://prove2.me/theorems/737687dc-70c7-4d9e-8957-8d1e59c1f1b2
-- title:
--   S: pt Equiv apply
-- statement:
--   The S construction uses the pt Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/PtEquivApply.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/PtEquivApply.lean#L53-L54

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S
open Formalism.BasicNotions

theorem Formalism.L2.S.ptEquiv_apply {K : Type*} [Zero K] {i : ℕ} (p : Formalism.MainNotions.S.Point K i) :
    (ptEquiv K i p).1 = ptList p := by sorry

attribute [defeq] Formalism.L2.S.ptEquiv_apply
