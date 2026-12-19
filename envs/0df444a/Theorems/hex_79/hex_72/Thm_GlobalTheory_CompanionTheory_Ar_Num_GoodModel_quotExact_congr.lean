-- Prove2me | Theorems.hex_79.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Num_GoodModel_quotExact_congr
-- name    : GlobalTheory.CompanionTheory.Ar.Num.GoodModel.quotExact_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T04:26:22.793859+00:00
-- url     : https://prove2.me/theorems/7972a0cd-da15-5ac2-9690-5bc67d88fe28
-- title:
--   Good Model: quot Exact congr
-- statement:
--   The Good Model construction uses the quot Exact congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticeEigenSplit.lean#L35-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticeEigenSplit.lean#L35-L55

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementDStatement
import Definitions.hex_8c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamiliesGlueToBundleStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_74.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFactsStatement
import Definitions.hex_03.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeLieBundleIntersectionStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_80.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeCharacterStatement
import Definitions.hex_f9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticePermutedStatement
import Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_InjectiveModPLatticeCharacterBoundStatement
import Definitions.hex_53.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.GoodModel

theorem GlobalTheory.CompanionTheory.Ar.Num.GoodModel.quotExact_congr {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {x : (Σ k, ι k) → Ω}
    {V V₁ V₂ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
    [AddCommGroup V₂] [Module Ω V₂]
    {A A' A₂ A₂' : (∀ k, ι k) → AddSubgroup V} {B B' B₂ B₂' : (∀ k, ι k) → AddSubgroup V₁}
    {C C' C₂ C₂' : (∀ k, ι k) → AddSubgroup V₂}
    (hA : ∀ s, mseg x s ≠ 0 → A s = A₂ s) (hA' : ∀ s, mseg x s ≠ 0 → A' s = A₂' s)
    (hB : ∀ s, mseg x s ≠ 0 → B s = B₂ s) (hB' : ∀ s, mseg x s ≠ 0 → B' s = B₂' s)
    (hC : ∀ s, mseg x s ≠ 0 → C s = C₂ s) (hC' : ∀ s, mseg x s ≠ 0 → C' s = C₂' s)
    (h : QuotExact O x A A' B B' C C') : QuotExact O x A₂ A₂' B₂ B₂' C₂ C₂' := by sorry
