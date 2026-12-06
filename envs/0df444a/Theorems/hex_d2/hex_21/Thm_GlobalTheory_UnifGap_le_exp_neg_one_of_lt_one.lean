-- Prove2me | Theorems.hex_d2.hex_21.Thm_GlobalTheory_UnifGap_le_exp_neg_one_of_lt_one
-- name    : GlobalTheory.UnifGap.le_exp_neg_one_of_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:12:12.004901+00:00
-- url     : https://prove2.me/theorems/d221a08b-d47a-5eae-9410-028443aaf3e3
-- title:
--   Unif Gap: le exp neg one of lt one
-- statement:
--   The Unif Gap construction uses the le exp neg one of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniformiserNormGapPadicEmbedding.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniformiserNormGapPadicEmbedding.lean#L15-L21

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
import Definitions.hex_6b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbedding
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
open GlobalTheory GlobalTheory.UnifGap
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.GeoTie
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ_[p])

theorem GlobalTheory.UnifGap.le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (hx : x < 1) : x ≤ WithZero.exp (-1) := by sorry
