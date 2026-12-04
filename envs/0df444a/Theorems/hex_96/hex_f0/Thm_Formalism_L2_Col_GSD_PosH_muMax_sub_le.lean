-- Prove2me | Theorems.hex_96.hex_f0.Thm_Formalism_L2_Col_GSD_PosH_muMax_sub_le
-- name    : Formalism.L2.Col.GSD.PosH.muMax_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:58:06.180164+00:00
-- url     : https://prove2.me/theorems/96f065b1-82aa-5eec-a99a-eb8049d09552
-- title:
--   Pos H: mu Max sub le
-- statement:
--   The Pos H construction uses the mu Max sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L445-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ToHLatLemmas.lean#L445-L466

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

theorem Formalism.L2.Col.GSD.PosH.muMax_sub_le [IsTotallyComplex K] {h : S.Ok} (hp : S.PosH h) {L : Submodule (𝓞 K) S.EqFun}
    (hL : Submodule.IsLattice K L) (U : Submodule K S.EqFun) (hU : U ≠ ⊥) :
    (S.subH h U (L.comap (U.subtype.restrictScalars (𝓞 K)))).muMax ≤ (S.toH h L).muMax := by sorry
