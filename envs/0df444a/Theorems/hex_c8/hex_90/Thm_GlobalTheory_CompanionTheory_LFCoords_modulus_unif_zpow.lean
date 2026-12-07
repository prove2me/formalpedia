-- Prove2me | Theorems.hex_c8.hex_90.Thm_GlobalTheory_CompanionTheory_LFCoords_modulus_unif_zpow
-- name    : GlobalTheory.CompanionTheory.LFCoords.modulus_unif_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:07.580417+00:00
-- url     : https://prove2.me/theorems/c8905981-9e10-5f4a-9934-db9c28bb7291
-- title:
--   LFCoords: modulus unif zpow
-- statement:
--   The LFCoords construction uses the modulus unif zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaCoordinatesBoundedRegion.lean#L79-L81

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFCoords
open Ad3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFCoords.modulus_unif_zpow (m : ℤ) :
    (modulus ((unifUnit F ^ m : Fˣ) : F) : ℝ) = (residueCard F : ℝ) ^ (-m) := by sorry
