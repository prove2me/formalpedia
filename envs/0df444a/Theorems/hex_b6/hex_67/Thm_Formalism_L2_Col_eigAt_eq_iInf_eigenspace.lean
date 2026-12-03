-- Prove2me | Theorems.hex_b6.hex_67.Thm_Formalism_L2_Col_eigAt_eq_iInf_eigenspace
-- name    : Formalism.L2.Col.eigAt_eq_iInf_eigenspace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:00:07.081341+00:00
-- url     : https://prove2.me/theorems/b6671f8e-e6da-5f71-b51a-0961c7257f46
-- title:
--   Col: eig At eq i Inf eigenspace
-- statement:
--   The Col construction uses the eig At eq i Inf eigenspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L42-L44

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

theorem Formalism.L2.Col.eigAt_eq_iInf_eigenspace (hss : ∀ i, (op i).IsFinitelySemisimple) (x : I → K) :
    eigAt op x = ⨅ i, (op i).eigenspace (x i) := by sorry
