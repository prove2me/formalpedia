-- Prove2me | Theorems.hex_74.hex_85.Thm_GlobalTheory_T_klt_of_adjunctionKlt_localModel
-- name    : GlobalTheory.T.klt_of_adjunctionKlt_localModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:36:48.754239+00:00
-- url     : https://prove2.me/theorems/7485e97e-0439-575e-a2a6-a927f70605a2
-- title:
--   T: klt of adjunction Klt local Model
-- statement:
--   The T construction uses the klt of adjunction Klt local Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KltOfAdjunctionKltLocalModelStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KltOfAdjunctionKltLocalModelStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfAdjunctionKltLocalModel
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_f6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfAdjunctionKltLocalModelStatement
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.klt_of_adjunctionKlt_localModel : GlobalTheory.Published.Principalisation → ∀ {L : Type} [Field L] (c : ℂ →+* L) (n : ℕ) (T : Subring L) (x : Fin n → L) (φ : L →₀ ℚ) (f : L) (S : Place c), IsLocModel c T → IsIntegrallyClosed T → TrBasis c x → f ∈ T → f ≠ 0 → S.IsPrimeOf T → S.ord f = 1 → S.disc (dForm c x) φ = 0 → EffAt c n T (dForm c x) φ → AdjKlt c n T S (dForm c x) (φ + Finsupp.single f 1) → Klt c n T (dForm c x) φ := by sorry
