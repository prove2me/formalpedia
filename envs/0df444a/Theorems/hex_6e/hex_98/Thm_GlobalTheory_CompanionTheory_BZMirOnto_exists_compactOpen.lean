-- Prove2me | Theorems.hex_6e.hex_98.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_compactOpen
-- name    : GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:13:22.58926+00:00
-- url     : https://prove2.me/theorems/6e980e60-e70b-5272-9fd6-4f1c2b41b170
-- title:
--   BZMir Onto: exists compact Open
-- statement:
--   The BZMir Onto construction uses the exists compact Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L251-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L251-L268

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirOnto
open GlobalTheory.SplitWeil.Model
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen (n : ℕ) (U : Set (Mir k n)) (hU : U ∈ 𝓝 (1 : Mir k n)) :
    ∃ K : Subgroup (Mir k n), IsOpen (K : Set (Mir k n)) ∧ IsCompact (K : Set (Mir k n)) ∧ (K : Set (Mir k n)) ⊆ U := by sorry
