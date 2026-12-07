-- Prove2me | Theorems.hex_50.hex_e8.Thm_GlobalTheory_CompanionTheory_LUGauge_mem_integers_of_ord_nonneg
-- name    : GlobalTheory.CompanionTheory.LUGauge.mem_integers_of_ord_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:35.26779+00:00
-- url     : https://prove2.me/theorems/50e806b5-4b6f-53cb-909b-cc14ee497940
-- title:
--   LUGauge: mem integers of ord nonneg
-- statement:
--   The LUGauge construction uses the mem integers of ord nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnramifiedGaugeEstimate.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnramifiedGaugeEstimate.lean#L10-L16

import Definitions.hex_70.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SummableUnitBounds_SBoundOf
import Definitions.hex_32.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedGaugeEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LUGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LUGauge.mem_integers_of_ord_nonneg {x : F} (hx : x ≠ 0) (h : 0 ≤ ord x) : x ∈ 𝒪[F] := by sorry
