-- Prove2me | Theorems.hex_b1.hex_2d.Thm_Formalism_L2_Col_GSD_PosH_sub_numbers
-- name    : Formalism.L2.Col.GSD.PosH.sub_numbers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:27.933143+00:00
-- url     : https://prove2.me/theorems/b12d2a4c-3e25-5cbc-a5b8-6c2ea05d19f8
-- title:
--   Pos H: sub numbers
-- statement:
--   The Pos H construction uses the sub numbers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L436-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L436-L443

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}

theorem Formalism.L2.Col.GSD.PosH.sub_numbers {h : S.Ok} (hp : S.PosH h) (L' : Submodule (𝓞 K) S.EqFun) (U : Submodule K S.EqFun)
    (L : Submodule (𝓞 K) U) (hL : L.FG) :
    (S.subH h U L).mu = (S.toH h (L.map (U.subtype.restrictScalars (𝓞 K)))).mu ∧
    (S.subH h U L).muMax = (S.toH h (L.map (U.subtype.restrictScalars (𝓞 K)))).muMax ∧
    (S.subH h U L).muMin = (S.toH h (L.map (U.subtype.restrictScalars (𝓞 K)))).muMin := by sorry
