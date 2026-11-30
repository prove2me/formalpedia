-- Prove2me | Theorems.hex_7e.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_Krd_DC_isOpen_dom
-- name    : PositivityTheory.SiegelWeilFormula.Krd.DC.isOpen_dom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:03:48.639641+00:00
-- url     : https://prove2.me/theorems/7eebd447-6415-50c7-9eac-683c8f3e9af3
-- title:
--   DC: is Open dom
-- statement:
--   The DC construction uses the is Open dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/DenseC.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/DenseC.lean#L27-L34

import Mathlib
import Definitions.hex_d1.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseCP
import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DC
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.SiegelWeilFormula.Krd.DC.isOpen_dom : IsOpen {Y : Matrix ι ι ℂ | IsUnit (1 - Y).det} := by sorry
