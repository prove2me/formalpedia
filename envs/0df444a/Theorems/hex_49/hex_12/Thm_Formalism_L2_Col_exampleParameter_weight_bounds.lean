-- Prove2me | Theorems.hex_49.hex_12.Thm_Formalism_L2_Col_exampleParameter_weight_bounds
-- name    : Formalism.L2.Col.exampleParameter_weight_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:50:52.291839+00:00
-- url     : https://prove2.me/theorems/49126e9c-a34c-57bf-b894-99c7ccaa082e
-- title:
--   Col: example Parameter weight bounds
-- statement:
--   The Col construction uses the example Parameter weight bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L777-L793
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L777-L793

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

theorem Formalism.L2.Col.exampleParameter_weight_bounds (j : ℕ) (hj : j ≤ Examples₂.R0.m) (i : Fin (Examples₂.R0.N j)) :
    -90 ≤ (Examples₂.lamOf Examples₂.hc0 j).w i ∧ (Examples₂.lamOf Examples₂.hc0 j).w i ≤ 53 := by sorry
