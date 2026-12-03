-- Prove2me | Theorems.hex_50.hex_01.Thm_Formalism_L2_Col_finrank_eigSum
-- name    : Formalism.L2.Col.finrank_eigSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:00:08.092597+00:00
-- url     : https://prove2.me/theorems/5001b8ec-12ab-5677-aa17-e5cad6a1df53
-- title:
--   Col: finrank eig Sum
-- statement:
--   The Col construction uses the finrank eig Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L123-L126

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

theorem Formalism.L2.Col.finrank_eigSum [FiniteDimensional K V] (hc : PairComm op) {F : Finset (I → K)}
    (hF : ∀ x, Occurs op x ↔ x ∈ F) (C : (I → K) → Prop) [DecidablePred C] :
    finrank K (eigSum op C) = ∑ x ∈ F.filter C, finrank K (eigAt op x) := by sorry
