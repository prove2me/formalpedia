-- Prove2me | Theorems.hex_c3.hex_88.Thm_GlobalTheory_CompanionTheory_CellTop_unit_of_basis
-- name    : GlobalTheory.CompanionTheory.CellTop.unit_of_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:23.043096+00:00
-- url     : https://prove2.me/theorems/c388d573-c7f8-5fd0-94be-481c91745ca4
-- title:
--   Cell Top: unit of basis
-- statement:
--   The Cell Top construction uses the unit of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L37-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L37-L117

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix Topology

theorem GlobalTheory.CompanionTheory.CellTop.unit_of_basis {R A ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing A] [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology R A]
    [ContinuousSMul R A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (f : R) (hf : f * f = f)
    (ho : IsOpen {a : R | IsUnit (1 - f + f * a)})
    (hi : ContinuousOn (fun a : R => Ring.inverse (1 - f + f * a)) {a : R | IsUnit (1 - f + f * a)}) :
    IsOpen {z : A | IsUnit (1 - algebraMap R A f + algebraMap R A f * z)} ∧
    ContinuousOn (fun z : A => Ring.inverse (1 - algebraMap R A f + algebraMap R A f * z))
      {z : A | IsUnit (1 - algebraMap R A f + algebraMap R A f * z)} := by sorry
