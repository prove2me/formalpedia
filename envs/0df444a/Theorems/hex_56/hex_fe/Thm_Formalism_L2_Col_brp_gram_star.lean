-- Prove2me | Theorems.hex_56.hex_fe.Thm_Formalism_L2_Col_brp_gram_star
-- name    : Formalism.L2.Col.brp_gram_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:51:58.055944+00:00
-- url     : https://prove2.me/theorems/56feca01-3630-5b06-ada8-cfc25d70d2c9
-- title:
--   Col: brp gram star
-- statement:
--   The Col construction uses the brp gram star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpStarLatLattice.lean#L253-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpStarLatLattice.lean#L253-L260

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
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}

theorem Formalism.L2.Col.brp_gram_star (hc : ∀ (φ : K →+* ℂ) (x : K), φ (star x) = starRingEnd ℂ (φ x)) (v : InfinitePlace K) {j : ℕ}
    (e : Fin j → Fin n → K) :
    gramPl (Pi.basisFun K (Fin n)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) v (fun a => star (e a)) =
      (gramPl (Pi.basisFun K (Fin n)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) v e).map (starRingEnd ℂ) := by sorry
