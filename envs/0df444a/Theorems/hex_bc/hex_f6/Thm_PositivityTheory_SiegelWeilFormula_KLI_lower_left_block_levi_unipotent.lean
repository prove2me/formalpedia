-- Prove2me | Theorems.hex_bc.hex_f6.Thm_PositivityTheory_SiegelWeilFormula_KLI_lower_left_block_levi_unipotent
-- name    : PositivityTheory.SiegelWeilFormula.KLI.lower_left_block_levi_unipotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:30.603476+00:00
-- url     : https://prove2.me/theorems/bcf653a9-36cd-54c2-ae40-29fca522c5d9
-- title:
--   KLI: lower left block levi unipotent
-- statement:
--   The KLI construction uses the lower left block levi unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/LowerLeftBlockLeviUnipotent.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/LowerLeftBlockLeviUnipotent.lean#L94-L97

import Definitions.hex_90.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_VacUnique
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
import Definitions.hex_10.hex_b8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LowerLeftBlockLeviUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
variable {sg : ℤˣ} {L : LOp m n}

theorem PositivityTheory.SiegelWeilFormula.KLI.lower_left_block_levi_unipotent (a b : Matrix (Fin n) (Fin n) ℂ) (ha : IsUnit a.det) (hb : bᴴ = b) :
    (mR (mG a * nG b)).toBlocks₂₁ = 0 := by sorry
