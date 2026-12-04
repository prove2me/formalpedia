-- Prove2me | Theorems.hex_aa.hex_fb.Thm_Formalism_L2_Col_brp_index_mu
-- name    : Formalism.L2.Col.brp_index_mu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:51:59.316704+00:00
-- url     : https://prove2.me/theorems/aafb1a2f-ae79-595f-b8ad-515834068a91
-- title:
--   Col: brp index mu
-- statement:
--   The Col construction uses the brp index mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpStarLatLattice.lean#L370-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpStarLatLattice.lean#L370-L378

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_5d.hex_83.Def_Formalism_MonomialMeanResidues_ZerosPerVariable
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (E : Type) [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable [IsTotallyComplex E]

theorem Formalism.L2.Col.brp_index_mu (L L' : Submodule (𝓞 E) (Fin n → E)) (hle : L ≤ L') (hL : Submodule.IsLattice E L)
    (hL' : Submodule.IsLattice E L') (hn : 0 < n) :
    (stdHL E L).mu = (stdHL E L').mu - 2 * Real.log (L.toAddSubgroup.relIndex L'.toAddSubgroup : ℝ) /
      ((Module.finrank ℚ E : ℝ) * (n : ℝ)) := by sorry
