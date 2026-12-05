-- Prove2me | Theorems.hex_93.hex_4e.Thm_GlobalTheory_UnitaryAvg_colSub_comp
-- name    : GlobalTheory.UnitaryAvg.colSub_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:16.915812+00:00
-- url     : https://prove2.me/theorems/934e9253-cbee-5e75-94af-f04be721e7e0
-- title:
--   Unitary Avg: col Sub comp
-- statement:
--   The Unitary Avg construction uses the col Sub comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean#L15-L25

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
import Theorems.hex_e9.hex_4f.Thm_GlobalTheory_MinorFrame_colSub_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
open scoped Pointwise
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.UnitaryAvg.colSub_comp {d a : ℕ} (u v : ι → Matrix (Fin a) (Fin a) ℂ) (P : Pol ι d a) :
    colSub u (colSub v P) = colSub (fun τ => u τ * v τ) P := by sorry
