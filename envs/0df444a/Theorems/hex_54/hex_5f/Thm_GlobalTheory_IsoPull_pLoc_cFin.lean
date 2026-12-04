-- Prove2me | Theorems.hex_54.hex_5f.Thm_GlobalTheory_IsoPull_pLoc_cFin
-- name    : GlobalTheory.IsoPull.pLoc_cFin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:45:48.312495+00:00
-- url     : https://prove2.me/theorems/545f09b8-efaf-5c35-9367-aaff3a119883
-- title:
--   Iso Pull: p Loc c Fin
-- statement:
--   The Iso Pull construction uses the p Loc c Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingEquivPlaceCorrespondencePlaceUnder.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingEquivPlaceCorrespondencePlaceUnder.lean#L203-L205

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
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
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
variable {e : K ≃+* M} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}

theorem GlobalTheory.IsoPull.pLoc_cFin (h : Over e v w) (x : Af K) : pLoc M w (cFin e x) = cLoc h (pLoc K v x) := by sorry
