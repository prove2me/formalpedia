-- Prove2me | Theorems.hex_88.hex_40.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_Glue_pairs_of_cube
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue.pairs_of_cube
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:58:01.58656+00:00
-- url     : https://prove2.me/theorems/88402a65-6985-55d3-a083-b3fcd76a6956
-- title:
--   Glue: pairs of cube
-- statement:
--   The Glue construction uses the pairs of cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedModuleSystemRestriction.lean#L48-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedModuleSystemRestriction.lean#L48-L79

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFamilySaturating
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_da.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGradedMapGlueD
import Definitions.hex_cd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCoboundaryOfPairsCocycle
import Definitions.hex_b8.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionCompatibleIteratedInjective
import Definitions.hex_e7.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_XProdPowSmulMemRangeResIter
import Definitions.hex_d9.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompatibleFamilyOfSingleton
import Definitions.hex_fa.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfEvEqZero
import Definitions.hex_d9.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsXProdPowSmulEqEv
import Definitions.hex_61.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SaturatedFgOfPowerTorsionKerCoker
import Definitions.hex_ec.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHomLocPiecesCompatible
import Definitions.hex_35.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedModuleSystemRestriction
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_left
import Theorems.hex_fb.hex_2c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_right
import Theorems.hex_f5.hex_4e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ij
import Theorems.hex_e0.hex_39.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ik
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_jk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue.pairs_of_cube {ι : Type} [LinearOrder ι] {A : Type} [CommRing A] (C : Cube.{0} ι A)
    (hpairs : ∀ c : ∀ i j : ι, C.obj {i, j}, (∀ i j k, Cube.res C (sub_triple_ij i j k) (c i j) +
      Cube.res C (sub_triple_jk i j k) (c j k) = Cube.res C (sub_triple_ik i j k) (c i k)) →
      ∃ b : ∀ i : ι, C.obj {i}, ∀ i j, c i j = Cube.res C (sub_pair_left i j) (b i) -
        Cube.res C (sub_pair_right i j) (b j))
    {P : Finset ι → Type} [∀ S, AddCommGroup (P S)] [∀ S, Module A (P S)]
    [∀ S, Module (MvPolynomial ι A) (P S)]
    (Qs : ∀ S, Submodule A (P S))
    (res : ∀ S S' : Finset ι, S ⊆ S' → P S →ₗ[MvPolynomial ι A] P S')
    (ψ : ∀ I : Finset ι, I.Nonempty → (C.obj I →ₗ[A] Qs I))
    (hb : ∀ I hI, Function.Bijective (ψ I hI))
    (hr : ∀ I J (hI : I.Nonempty) (hJ : J.Nonempty) (h : I ⊆ J) (z : C.obj I),
      (ψ J hJ (Cube.res C h z) : P J) = res I J h (ψ I hI z : P I))
    (c : ∀ i j : ι, P {i, j}) (hc : ∀ i j, c i j ∈ Qs {i, j})
    (hcoc : ∀ i j k, res {i, j} {i, j, k} (sub_triple_ij i j k) (c i j) +
      res {j, k} {i, j, k} (sub_triple_jk i j k) (c j k) =
        res {i, k} {i, j, k} (sub_triple_ik i j k) (c i k)) :
    ∃ b : ∀ i : ι, P {i}, (∀ i, b i ∈ Qs {i}) ∧
      ∀ i j, c i j = res {i} {i, j} (sub_pair_left i j) (b i) -
        res {j} {i, j} (sub_pair_right i j) (b j) := by sorry
