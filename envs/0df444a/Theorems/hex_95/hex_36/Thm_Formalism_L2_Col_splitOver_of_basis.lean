-- Prove2me | Theorems.hex_95.hex_36.Thm_Formalism_L2_Col_splitOver_of_basis
-- name    : Formalism.L2.Col.splitOver_of_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:59:55.660845+00:00
-- url     : https://prove2.me/theorems/953659ce-6f88-56f4-8fa1-04aacaa03114
-- title:
--   Col: split Over of basis
-- statement:
--   The Col construction uses the split Over of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L461-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L461-L468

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
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V] {op : I → End K V}

theorem Formalism.L2.Col.splitOver_of_basis (b : Basis J K V) (e : J → I → K) (h : ∀ i j, op i (b j) = e j i • b j) :
    SplitOver op := by sorry
