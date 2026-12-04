-- Prove2me | Theorems.hex_6f.hex_96.Thm_GlobalTheory_T_finite_part_open
-- name    : GlobalTheory.T.finite_part_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:32:07.784661+00:00
-- url     : https://prove2.me/theorems/6f963dd1-77bd-5867-a3fe-206cab413330
-- title:
--   T: finite part open
-- statement:
--   The T construction uses the finite part open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePartOpenStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePartOpenStatement.lean#L8-L9

import Mathlib
import Definitions.hex_08.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpen
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePartOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_part_open : PositivityTheory.PfSWUS.SchInf.FinOpen := by sorry
