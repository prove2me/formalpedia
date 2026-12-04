-- Prove2me | Theorems.hex_69.hex_b2.Thm_Formalism_L2_Col_col_upSet_class_inj
-- name    : Formalism.L2.Col.col_upSet_class_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:51:13.465672+00:00
-- url     : https://prove2.me/theorems/69b2e3d5-0a71-57c9-a7ae-ce8d421b4260
-- title:
--   Col: col up Set class inj
-- statement:
--   The Col construction uses the col up Set class inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L220-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L220-L243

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.col_upSet_class_inj (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (P : {P // P ∈ Pr.vT u}) (d d1 d2 : DecoSet X.E (R.N 0) (Pr.vT u) Pr.vGs)
    (h1 : d1 ∈ d.upSet P (Pr.T u : 𝓞 X.E)) (h2 : d2 ∈ d.upSet P (Pr.T u : 𝓞 X.E))
    (hc : (colGSD W Ch u 0).cls d1 = (colGSD W Ch u 0).cls d2) : d1 = d2 := by sorry
