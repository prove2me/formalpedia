-- Prove2me | Theorems.hex_4c.hex_69.Thm_GlobalTheory_CompanionTheory_IwasawaShell_modulus_unif_zpow
-- name    : GlobalTheory.CompanionTheory.IwasawaShell.modulus_unif_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:37.041195+00:00
-- url     : https://prove2.me/theorems/4c692932-cd70-56d0-99a1-9c18cf6c8947
-- title:
--   Iwasawa Shell: modulus unif zpow
-- statement:
--   The Iwasawa Shell construction uses the modulus unif zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L17-L32

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaShell
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.IwasawaShell.modulus_unif_zpow (k : ℤ) :
    (modulus (((unifUnit F) ^ k : Fˣ) : F) : ℝ) = (residueCard F : ℝ) ^ (-k) := by sorry
