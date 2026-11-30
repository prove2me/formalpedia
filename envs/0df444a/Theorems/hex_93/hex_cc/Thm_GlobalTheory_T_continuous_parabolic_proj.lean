-- Prove2me | Theorems.hex_93.hex_cc.Thm_GlobalTheory_T_continuous_parabolic_proj
-- name    : GlobalTheory.T.continuous_parabolic_proj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:28.50824+00:00
-- url     : https://prove2.me/theorems/93cc80d5-e26b-5c50-9092-cfe2f1e9f6c3
-- title:
--   T: continuous parabolic proj
-- statement:
--   The T construction uses the continuous parabolic proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousParabolicProjStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousParabolicProjStatement.lean#L8-L9

import Mathlib
import Definitions.hex_92.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProj
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_a5.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_parabolic_proj : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ), Continuous (gpProj k m j) := by sorry
