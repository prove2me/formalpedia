-- Prove2me | Theorems.hex_9d.hex_0c.Thm_Formalism_L2_Col_span_sup_span
-- name    : Formalism.L2.Col.span_sup_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:00:04.469306+00:00
-- url     : https://prove2.me/theorems/9d0c8744-337c-5d16-8c12-0f2609fad9c6
-- title:
--   Col: span sup span
-- statement:
--   The Col construction uses the span sup span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L477-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L477-L482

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

theorem Formalism.L2.Col.span_sup_span (b : Basis J K V) (e : J → I → K) (C : (I → K) → Prop) :
    Submodule.span K (b '' {j | C (e j)}) ⊔ Submodule.span K (b '' {j | ¬ C (e j)}) = ⊤ := by sorry
