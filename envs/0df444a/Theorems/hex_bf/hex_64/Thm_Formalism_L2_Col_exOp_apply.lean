-- Prove2me | Theorems.hex_bf.hex_64.Thm_Formalism_L2_Col_exOp_apply
-- name    : Formalism.L2.Col.exOp_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:01.858325+00:00
-- url     : https://prove2.me/theorems/bf643abe-aa2f-524c-881a-8fda1e9c43af
-- title:
--   Col: ex Op apply
-- statement:
--   The Col construction uses the ex Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L702-L709
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L702-L709

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial

theorem Formalism.L2.Col.exOp_apply (x : Unit × ℕ) (j : Fin 2) :
    exOp x (Pi.basisFun ℚ (Fin 2) j) = exSys j x • Pi.basisFun ℚ (Fin 2) j := by sorry
