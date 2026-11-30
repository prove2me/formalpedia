-- Prove2me | Theorems.hex_83.hex_6c.Thm_GlobalTheory_T_block_central_element_commutes_levi
-- name    : GlobalTheory.T.block_central_element_commutes_levi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:07.625354+00:00
-- url     : https://prove2.me/theorems/836c00bf-1003-590d-80b2-5ae72791716a
-- title:
--   T: block central element commutes levi
-- statement:
--   The T construction uses the block central element commutes levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockCentralElementCommutesLeviStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockCentralElementCommutesLeviStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockCentralElementCommutesLevi
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_ba.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockCentralElementCommutesLeviStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.block_central_element_commutes_levi : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (t : kˣ) (j : Fin h), ∀ y ∈ GroundTheory.Automorphic.Parabolic.levi k N (Zl.JC.blockIdx d hd), leviEmb k (stdBlocks d hd) (Zl.JC.zj d t j) * y = y * leviEmb k (stdBlocks d hd) (Zl.JC.zj d t j) := by sorry
