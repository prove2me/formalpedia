-- Prove2me | Theorems.hex_4a.hex_d5.Thm_GlobalTheory_FieldPair_AdjModel_plane_threshold
-- name    : GlobalTheory.FieldPair.AdjModel.plane_threshold
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:13:42.510174+00:00
-- url     : https://prove2.me/theorems/4ad508e7-d5b8-5c70-b514-905db78781ec
-- title:
--   Adj Model: plane threshold
-- statement:
--   The Adj Model construction uses the plane threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L330-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFreeGenOfFormallyEtale.lean#L330-L397

import Mathlib
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_7b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdDFormNonneg
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFreeGenOfFormallyEtale
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_be.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_disc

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
open GlobalTheory.TopForm
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.AdjModel
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}

theorem GlobalTheory.FieldPair.AdjModel.plane_threshold (k : Type) [Field k] [CharZero k] :
    ∃ (K : Type) (_ : Field K) (c : k →+* K) (Q : Subring K) (S : Place c) (x : Fin 2 → K),
      IsLocModel c Q ∧ TrBasis c x ∧ dForm c x ≠ 0 ∧ S.IsPrimeOf Q ∧ S.ord (x 0) = 1 ∧
      (∀ i, x i ≠ 0) ∧
      (∀ s : ℚ, S.disc (dForm c x) (Finsupp.single (x 0) 1 + Finsupp.single (x 1) s) = -1 ∧
        ¬ Klt c 2 Q (dForm c x) (Finsupp.single (x 0) 1 + Finsupp.single (x 1) s) ∧
        (AdjKlt c 2 Q S (dForm c x) (Finsupp.single (x 0) 1 + Finsupp.single (x 1) s) ↔ s < 1)) ∧
      ∃ (hQ : IsLocModel c Q) (t u : Q) (E : Place c),
        Ideal.span {t, u} = (letI := hQ.isLocalRing; IsLocalRing.maximalIdeal Q) ∧
        ringKrullDim Q = 2 ∧ E.IsPrimeOf Q ∧ (t : K) = x 0 ∧ (u : K) = x 1 ∧ E.ord (x 1) = 1 ∧
        ∀ P : Place c, P.IsPrimeOf Q → P.ring ≠ E.ring → P.ord (x 1) = 0 := by sorry
