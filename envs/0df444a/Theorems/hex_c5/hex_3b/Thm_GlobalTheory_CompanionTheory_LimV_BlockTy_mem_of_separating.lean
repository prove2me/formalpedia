-- Prove2me | Theorems.hex_c5.hex_3b.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_mem_of_separating
-- name    : GlobalTheory.CompanionTheory.LimV.BlockTy.mem_of_separating
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:47:34.255609+00:00
-- url     : https://prove2.me/theorems/c53b82cb-d22b-5221-ac59-b9411d501200
-- title:
--   Block Ty: mem of separating
-- statement:
--   The Block Ty construction uses the mem of separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitBlockTypes.lean#L20-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitBlockTypes.lean#L20-L63

import Mathlib
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
import Definitions.hex_02.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestriction
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.BlockTy

theorem GlobalTheory.CompanionTheory.LimV.BlockTy.mem_of_separating {X Y M : Type} [AddCommGroup M] [Module ℂ M] (W : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ W] (v : X → M) (e : Y → M →ₗ[ℂ] ℂ) (hsep : ∀ m, (∀ y, e y m = 0) → m = 0)
    (l : M →ₗ[ℂ] ℂ) (hW : ∀ y, (fun x => e y (v x)) ∈ W) : (fun x => l (v x)) ∈ W := by sorry
