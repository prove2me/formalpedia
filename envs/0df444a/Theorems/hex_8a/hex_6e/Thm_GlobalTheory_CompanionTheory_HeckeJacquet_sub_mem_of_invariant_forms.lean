-- Prove2me | Theorems.hex_8a.hex_6e.Thm_GlobalTheory_CompanionTheory_HeckeJacquet_sub_mem_of_invariant_forms
-- name    : GlobalTheory.CompanionTheory.HeckeJacquet.sub_mem_of_invariant_forms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:11:56.995489+00:00
-- url     : https://prove2.me/theorems/8a6e9f4f-0939-58a6-90dd-53f77b13678c
-- title:
--   Hecke Jacquet: sub mem of invariant forms
-- statement:
--   The Hecke Jacquet construction uses the sub mem of invariant forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenRight.lean#L16-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenRight.lean#L16-L59

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_da.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriBlockUpperLeviLower
import Definitions.hex_02.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenIsCompactPrincipal
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlace
import Definitions.hex_cf.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeJacquet
open GroundTheory.Automorphic

theorem GlobalTheory.CompanionTheory.HeckeJacquet.sub_mem_of_invariant_forms {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : GroundTheory.Automorphic.IsSmooth ρ) {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hKo : IsOpen (K : Set G)) (P : Submodule ℂ V) (w t : V)
    (hw : ∀ x ∈ K, ρ x w - w ∈ P) (ht : t ∈ fixedVectors ρ K)
    (hl : ∀ l : Module.Dual ℂ V, (∀ x ∈ K, l ∘ₗ ρ x = l) → l w = l t) : t - w ∈ P := by sorry
