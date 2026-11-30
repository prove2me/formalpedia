-- Prove2me | Theorems.hex_6f.hex_45.Thm_GlobalTheory_CompanionTheory_BZMirOnto_isOpen_fixed_of_subgroup
-- name    : GlobalTheory.CompanionTheory.BZMirOnto.isOpen_fixed_of_subgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:13:23.726653+00:00
-- url     : https://prove2.me/theorems/6f451ffb-92f4-5065-b01e-3216d7f55c4b
-- title:
--   BZMir Onto: is Open fixed of subgroup
-- statement:
--   The BZMir Onto construction uses the is Open fixed of subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenFixedOfSubgroup.lean#L55-L65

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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.BZMirOnto.isOpen_fixed_of_subgroup {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
    (hK : IsOpen (K : Set G)) (v : V) (h : ∀ x ∈ K, ρ x v = v) : IsOpen {g : G | ρ g v = v} := by sorry
