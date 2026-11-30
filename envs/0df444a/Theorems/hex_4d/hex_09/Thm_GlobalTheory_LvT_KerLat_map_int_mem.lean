-- Prove2me | Theorems.hex_4d.hex_09.Thm_GlobalTheory_LvT_KerLat_map_int_mem
-- name    : GlobalTheory.LvT.KerLat.map_int_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:40:53.238533+00:00
-- url     : https://prove2.me/theorems/4d09e070-e381-5097-8fd4-af0f8833e478
-- title:
--   Ker Lat: map int mem
-- statement:
--   The Ker Lat construction uses the map int mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L513-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L513-L525

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_b2.hex_52.Thm_Formalism_MainNotions_product_first_zeroth_parts_blk_ten
import Theorems.hex_33.hex_8c.Thm_Formalism_MainNotions_product_first_zeroth_parts_delSq_wSh
import Theorems.hex_1a.hex_be.Thm_Formalism_MainNotions_product_first_zeroth_parts_tenM_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk IntSpan tenM tenM_apply blk_ten wSh delSq_wSh)

theorem GlobalTheory.LvT.KerLat.map_int_mem (R : Type) [CommRing R] {n : ℕ} (lam : DomWeight n)
    {f : MvPolynomial (Fin n × Fin n) ℤ} (hf : f ∈ delSq ℤ n lam) : map (Int.castRingHom R) f ∈ delSq R n lam := by sorry
