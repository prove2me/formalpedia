-- Prove2me | Theorems.hex_80.hex_aa.Thm_Formalism_L2_Col_eigProj_apply_of_mem_not
-- name    : Formalism.L2.Col.eigProj_apply_of_mem_not
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:00:00.735969+00:00
-- url     : https://prove2.me/theorems/80aac8bc-b1f1-5bbc-9449-0a36deaba8dd
-- title:
--   Col: eig Proj apply of mem not
-- statement:
--   The Col construction uses the eig Proj apply of mem not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L163-L167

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
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}

theorem Formalism.L2.Col.eigProj_apply_of_mem_not [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    {C : (I → K) → Prop} {v : V} (hv : v ∈ eigSum op fun x => ¬ C x) : eigProj hc hs C v = 0 := by sorry
