-- Prove2me | Theorems.hex_4a.hex_50.Thm_Formalism_L2_Col_eigSumOver_eq_eigSum
-- name    : Formalism.L2.Col.eigSumOver_eq_eigSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:59:56.232492+00:00
-- url     : https://prove2.me/theorems/4a501f39-87a2-5662-8df7-74fd69f72f7d
-- title:
--   Col: eig Sum Over eq eig Sum
-- statement:
--   The Col construction uses the eig Sum Over eq eig Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L396-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L396-L414

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}

theorem Formalism.L2.Col.eigSumOver_eq_eigSum [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    (C : (I → L) → Prop) :
    eigSumOver L op C = eigSum op (fun x => C fun i => algebraMap K L (x i)) := by sorry
