-- Prove2me | Theorems.hex_54.hex_a3.Thm_GlobalTheory_FieldPair_klt_of_adjKlt_locModel
-- name    : GlobalTheory.FieldPair.klt_of_adjKlt_locModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:26:09.45762+00:00
-- url     : https://prove2.me/theorems/54a30d76-2083-52a8-975e-aee54c379ee3
-- title:
--   Field Pair: klt of adj Klt loc Model
-- statement:
--   The Field Pair construction uses the klt of adj Klt loc Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KltOfAdjunctionKltLocalModel.lean#L57-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KltOfAdjunctionKltLocalModel.lean#L57-L154

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveVarietyOfIsLocalRingOfVarietyPoiStatement
import Definitions.hex_d8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairDataStatement
import Definitions.hex_4c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPlaceEquivOfRingEquivOverConstantsStatement
import Definitions.hex_06.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltAlongPlaceNeighboursRingEquivStatement
import Definitions.hex_4a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrdQEqOrdDivOfRationalCombinationStatement
import Definitions.hex_0b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InversionOfAdjunctionProjStatement
import Definitions.hex_16.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverLocallyOfFiniteType
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfAdjunctionKltLocalModel
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_be.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_disc
import Theorems.hex_5b.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_disc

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open GlobalTheory GlobalTheory.FieldPair

theorem GlobalTheory.FieldPair.klt_of_adjKlt_locModel : GlobalTheory.Published.Principalisation → ∀ {L : Type} [Field L] (c : ℂ →+* L)
    (n : ℕ) (T : Subring L) (x : Fin n → L) (φ : L →₀ ℚ) (f : L) (S : Place c), IsLocModel c T →
    IsIntegrallyClosed T → TrBasis c x → f ∈ T → f ≠ 0 → S.IsPrimeOf T → S.ord f = 1 →
    S.disc (dForm c x) φ = 0 → EffAt c n T (dForm c x) φ →
    AdjKlt c n T S (dForm c x) (φ + Finsupp.single f 1) → Klt c n T (dForm c x) φ := by sorry
