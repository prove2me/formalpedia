-- Prove2me | Theorems.hex_a4.hex_86.Thm_GlobalTheory_CompanionTheory_LeibPhi_continuous_gpProj_phi
-- name    : GlobalTheory.CompanionTheory.LeibPhi.continuous_gpProj_phi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:33:09.760445+00:00
-- url     : https://prove2.me/theorems/a486f563-0e34-57d9-b283-42a56132a92f
-- title:
--   Leib Phi: continuous gp Proj phi
-- statement:
--   The Leib Phi construction uses the continuous gp Proj phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousParabolicProj.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousParabolicProj.lean#L9-L11

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_92.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProj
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi

theorem GlobalTheory.CompanionTheory.LeibPhi.continuous_gpProj_phi : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (m j : ℕ), Continuous (gpProj k m j) := by sorry
