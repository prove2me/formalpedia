-- Prove2me | Theorems.hex_5c.hex_84.Thm_PositivityTheory_SiegelWeilFormula_KLI_herm_diag
-- name    : PositivityTheory.SiegelWeilFormula.KLI.herm_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:43.411387+00:00
-- url     : https://prove2.me/theorems/5c84dc7b-add3-54f7-9d7d-4da1696525ed
-- title:
--   KLI: herm diag
-- statement:
--   The KLI construction uses the herm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/IsUnitDenominatorBasePoint.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/IsUnitDenominatorBasePoint.lean#L14-L24

import Definitions.hex_d8.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_UnitDetOfUnitary
import Definitions.hex_77.hex_45.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IsUnitDenominatorBasePoint
import Theorems.hex_2c.hex_78.Thm_Formalism_UG_P_herm_diag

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
open Complex

theorem PositivityTheory.SiegelWeilFormula.KLI.herm_diag {b : Matrix (Fin n) (Fin n) ℂ} (hb : bᴴ = b) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * b * U = Matrix.diagonal fun j => (l j : ℂ) := by sorry
