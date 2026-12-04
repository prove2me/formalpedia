-- Prove2me | Theorems.hex_51.hex_26.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_serre_cech_pairs
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.serre_cech_pairs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:22.488881+00:00
-- url     : https://prove2.me/theorems/5126ab31-10f6-514d-9107-347b7c8b3c50
-- title:
--   Lift: serre cech pairs
-- statement:
--   The Lift construction uses the serre cech pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedModuleSystemRestriction.lean#L85-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedModuleSystemRestriction.lean#L85-L116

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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.serre_cech_pairs : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (A : Type) [CommRing A] [IsNoetherianRing A] (P : Finset ι → Type) [∀ S, AddCommGroup (P S)] [∀ S, Module A (P S)] [∀ S, Module (MvPolynomial ι A) (P S)] [∀ S, IsScalarTower A (MvPolynomial ι A) (P S)] (𝒢 : ∀ S, ℤ → Submodule A (P S)) [∀ S, PolyGradedSMul ι (𝒢 S)] [∀ S, DirectSum.Decomposition (𝒢 S)] (res : ∀ S S' : Finset ι, S ⊆ S' → P S →ₗ[MvPolynomial ι A] P S'), (∀ S S' (h : S ⊆ S'), IsGradedMap (𝒢 S) (𝒢 S') (res S S' h)) → (∀ S (h : S ⊆ S) a, res S S h a = a) → (∀ S S' S'' (h : S ⊆ S') (h' : S' ⊆ S'') a, res S' S'' h' (res S S' h a) = res S S'' (h.trans h') a) → (∀ (i : ι) (S : Finset ι), i ∈ S → Function.Bijective fun m : P S => (MvPolynomial.X i : MvPolynomial ι A) • m) → (∀ (S : Finset ι) (j : ι) (a : P S), S.Nonempty → res S (insert j S) (Finset.subset_insert j S) a = 0 → ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial ι A) ^ k • a = 0) → (∀ (S : Finset ι) (j : ι) (b : P (insert j S)), S.Nonempty → ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial ι A) ^ k • b ∈ LinearMap.range (res S (insert j S) (Finset.subset_insert j S))) → (∀ i : ι, ∃ s : Finset (P {i}), ∀ m : P {i}, ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι A) ^ k • m ∈ Submodule.span (MvPolynomial ι A) (s : Set (P {i}))) → ∃ t₀ : ℤ, ∀ t, t₀ ≤ t → ∀ c : ∀ i j : ι, P {i, j}, (∀ i j, c i j ∈ 𝒢 {i, j} t) → (∀ i j k, res {i, j} {i, j, k} (sub_triple_ij i j k) (c i j) + res {j, k} {i, j, k} (sub_triple_jk i j k) (c j k) = res {i, k} {i, j, k} (sub_triple_ik i j k) (c i k)) → ∃ b : ∀ i : ι, P {i}, (∀ i, b i ∈ 𝒢 {i} t) ∧ ∀ i j, c i j = res {i} {i, j} (sub_pair_left i j) (b i) - res {j} {i, j} (sub_pair_right i j) (b j) := by sorry
