-- Prove2me | Theorems.hex_76.hex_43.Thm_GlobalTheory_IsoPull_norm_coord
-- name    : GlobalTheory.IsoPull.norm_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:45:48.379477+00:00
-- url     : https://prove2.me/theorems/7643d4af-c03c-520c-8595-7464c9b998fb
-- title:
--   Iso Pull: norm coord
-- statement:
--   The Iso Pull construction uses the norm coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingEquivPlaceCorrespondencePlaceUnder.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingEquivPlaceCorrespondencePlaceUnder.lean#L34-L36

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_e1.hex_db.Thm_GlobalTheory_QuadraticEtale_norm_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IsoPull
variable {E : Type} [Field E]

theorem GlobalTheory.IsoPull.norm_coord (τ : E →+* ℂ) (x : Cinf E) : ‖coord τ x‖ = ‖x (InfinitePlace.mk τ)‖ := by sorry
