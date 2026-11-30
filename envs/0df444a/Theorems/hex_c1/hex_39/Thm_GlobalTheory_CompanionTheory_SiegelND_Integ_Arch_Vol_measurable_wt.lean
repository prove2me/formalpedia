-- Prove2me | Theorems.hex_c1.hex_39.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Vol_measurable_wt
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Vol.measurable_wt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:12.312138+00:00
-- url     : https://prove2.me/theorems/c139aed4-cc53-54c5-8219-0720cfcfcf34
-- title:
--   Vol: measurable wt
-- statement:
--   The Vol construction uses the measurable wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetConjUnitary.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetConjUnitary.lean#L26-L28

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Vol

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Vol.measurable_wt (l : ℝ) : Measurable (wt l) := by sorry
