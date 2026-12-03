-- Prove2me | Theorems.hex_d6.hex_3f.Thm_Formalism_L2_Col_blockSumOver_eq_blockSum
-- name    : Formalism.L2.Col.blockSumOver_eq_blockSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:00:11.932349+00:00
-- url     : https://prove2.me/theorems/d63f9860-be99-5341-bf30-59f1b95bab45
-- title:
--   Col: block Sum Over eq block Sum
-- statement:
--   The Col construction uses the block Sum Over eq block Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L667-L671
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L667-L671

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
variable {K V Pl : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.L2.Col.blockSumOver_eq_blockSum [FiniteDimensional K V] (L : Type) [Field L] [Algebra K L] (n : ℕ)
    (q : Pl → ℕ) (t : ℕ) (bl : List (Pl → K)) {op : Pl × ℕ → End K V} (hc : PairComm op)
    (hs : SplitOver op) : blockSumOver L n q t bl op = blockSum n q t bl op := by sorry
