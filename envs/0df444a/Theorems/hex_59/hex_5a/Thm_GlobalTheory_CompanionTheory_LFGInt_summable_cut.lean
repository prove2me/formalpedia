-- Prove2me | Theorems.hex_59.hex_5a.Thm_GlobalTheory_CompanionTheory_LFGInt_summable_cut
-- name    : GlobalTheory.CompanionTheory.LFGInt.summable_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:04.081834+00:00
-- url     : https://prove2.me/theorems/595af779-96d3-53ab-9e7c-e180a67c88c6
-- title:
--   LFGInt: summable cut
-- statement:
--   The LFGInt construction uses the summable cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableZFOfBound.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableZFOfBound.lean#L17-L37

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_57.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedShellFormula
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
import Definitions.hex_6d.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableZFOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFGInt
open Ad3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFGInt.summable_cut {p r C B : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun k : ℤ => ‖(((if p ^ k ≤ B then C * r ^ k else 0 : ℝ) : ℂ))‖ := by sorry
