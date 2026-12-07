-- Prove2me | Theorems.hex_5f.hex_9c.Thm_GlobalTheory_CompanionTheory_IwasawaShell_Q_succ_subset
-- name    : GlobalTheory.CompanionTheory.IwasawaShell.Q_succ_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:29.345719+00:00
-- url     : https://prove2.me/theorems/5f9c7acf-9fdd-5465-8e89-ef7d31cd24ee
-- title:
--   Iwasawa Shell: Q succ subset
-- statement:
--   The Iwasawa Shell construction uses the Q succ subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L83-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L83-L112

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

theorem GlobalTheory.CompanionTheory.IwasawaShell.Q_succ_subset {ϖ : Fˣ} {B : Finset F} (h : Ad3.R.Reps ϖ B) (j : ℕ) :
    Q F ((j + 1 : ℕ) : ℤ) ⊆ ⋃ b ∈ B,
      (fun g => Ad3.uni2 (-((((unifUnit F) ^ (-((j + 1 : ℕ) : ℤ)) : Fˣ) : F) * b)) * g) ⁻¹' Q F j := by sorry
