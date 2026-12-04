-- Prove2me | Theorems.hex_9c.hex_ae.Thm_Formalism_L2_Col_GSD_nbr_ne_zero
-- name    : Formalism.L2.Col.GSD.nbr_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:55:19.524056+00:00
-- url     : https://prove2.me/theorems/9caeaa70-ac0b-597e-85c7-193212afa87f
-- title:
--   GSD: nbr ne zero
-- statement:
--   The GSD construction uses the nbr ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L165-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L165-L174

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)

theorem Formalism.L2.Col.GSD.nbr_ne_zero [Nontrivial S.V] (h : S.Ok) (hf : S.Free) (A : Module.End K S.EqFun) (nb : S.D → Finset S.D)
    (hA : ∀ (φ : S.EqFun) (d : S.D), ((A φ : S.EqFun) : S.D → S.V) d = ∑ d' ∈ nb d, (φ : S.D → S.V) d')
    {d d0 : S.D} (hd0 : d0 ∈ nb d) (hinj : ∀ d' ∈ nb d, S.cls d' = S.cls d0 → d' = d0) : A ≠ 0 := by sorry
