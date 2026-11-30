-- Prove2me | Theorems.hex_d9.hex_71.Thm_GlobalTheory_AvChartCompare_IsPrimeUnder_p_mem
-- name    : GlobalTheory.AvChartCompare.IsPrimeUnder.p_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:41.941756+00:00
-- url     : https://prove2.me/theorems/d971d447-a19f-5c9e-ab7a-df383ddcafb0
-- title:
--   Is Prime Under: p mem
-- statement:
--   The Is Prime Under construction uses the p mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/OpExistsEqAdd.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/OpExistsEqAdd.lean#L38-L39

import Mathlib
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_62.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LieMatrixCoordinates
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_1c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscriminantGramUnit
import Definitions.hex_73.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueMaximalAbovePlace
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIff
import Definitions.hex_b7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpExistsEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.AvChartCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SplitUnramifiedPlaces
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
open GlobalTheory.AvChartCompare.IsPrimeUnder
variable {w : Place p R} {P : Ideal R}

theorem GlobalTheory.AvChartCompare.IsPrimeUnder.p_mem (h : IsPrimeUnder w P) : (p : w.Ow) ∈ P.map w.toOw := by sorry
