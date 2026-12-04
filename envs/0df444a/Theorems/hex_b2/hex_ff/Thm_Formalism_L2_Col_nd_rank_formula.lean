-- Prove2me | Theorems.hex_b2.hex_ff.Thm_Formalism_L2_Col_nd_rank_formula
-- name    : Formalism.L2.Col.nd_rank_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T12:57:17.541303+00:00
-- url     : https://prove2.me/theorems/b2ff836d-e7a2-5df5-84a1-47ba3054f6e7
-- title:
--   Col: nd rank formula
-- statement:
--   The Col construction uses the nd rank formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L929-L936
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L929-L936

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder

theorem Formalism.L2.Col.nd_rank_formula (u : ndPr.Word) :
    finrank ndX.K (MramV ndW ndCh u) * 763521676554816 = finrank ndX.K (MfV ndW ndCh u) * 763521676554815 := by sorry
