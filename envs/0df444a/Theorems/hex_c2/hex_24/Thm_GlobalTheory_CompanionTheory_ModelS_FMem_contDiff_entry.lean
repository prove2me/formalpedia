-- Prove2me | Theorems.hex_c2.hex_24.Thm_GlobalTheory_CompanionTheory_ModelS_FMem_contDiff_entry
-- name    : GlobalTheory.CompanionTheory.ModelS.FMem.contDiff_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:23:32.302121+00:00
-- url     : https://prove2.me/theorems/c224ad9f-9382-5b10-87eb-6bde09aa8a2e
-- title:
--   FMem: cont Diff entry
-- statement:
--   The FMem construction uses the cont Diff entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionSmooth.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionSmooth.lean#L14-L15

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionSmooth
import Theorems.hex_ca.hex_d6.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_entry
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_d2.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_contDiff_entry
import Theorems.hex_46.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_contDiff_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FMem
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.FMem.contDiff_entry (a b : Fin n) : ContDiff ℝ ∞ (fun g : Mat n => g a b) := by sorry
