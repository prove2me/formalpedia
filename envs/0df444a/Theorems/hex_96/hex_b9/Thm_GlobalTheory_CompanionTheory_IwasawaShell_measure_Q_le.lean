-- Prove2me | Theorems.hex_96.hex_b9.Thm_GlobalTheory_CompanionTheory_IwasawaShell_measure_Q_le
-- name    : GlobalTheory.CompanionTheory.IwasawaShell.measure_Q_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:30.60949+00:00
-- url     : https://prove2.me/theorems/96b97c9a-11e6-59aa-86eb-d969657c12b0
-- title:
--   Iwasawa Shell: measure Q le
-- statement:
--   The Iwasawa Shell construction uses the measure Q le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L114-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L114-L135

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

theorem GlobalTheory.CompanionTheory.IwasawaShell.measure_Q_le (μ : Measure (GL (Fin 2) F)) [μ.IsMulLeftInvariant] (j : ℕ) :
    μ (Q F j) ≤ (residueCard F : ℝ≥0∞) ^ j * μ (GLnLocal.integralGL F 2 : Set (GL (Fin 2) F)) := by sorry
