-- Prove2me | Theorems.hex_5d.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Num_LineCk_line_step
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LineCk.line_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:19:25.80114+00:00
-- url     : https://prove2.me/theorems/5dfa6768-48f1-53ba-8a9d-50a73f2038b2
-- title:
--   Line Ck: line step
-- statement:
--   The Line Ck construction uses the line step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L161-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L161-L212

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_24.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LineCk
variable {O : Type*} [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Num.LineCk.line_step (ϖ : O) (x : (Σ k, ι k) → Ω) {u u' : Ω} {a a' : K → ℤ} {f g : MRing ι O}
    {bf bg : K → ℕ} (hf : IsMultiHomog f bf) (hg : IsMultiHomog g bg)
    (hb : ∀ k, (bf k : ℤ) - bg k = a k - a' k) (hG : aeval x g ≠ 0)
    (hgen : aeval x f * u = aeval x g * u')
    (hU : ∀ W : Ideal (MRing ι O), W.IsPrime → pointIdeal O x ≤ W → IsRelevant W →
      (C ϖ : MRing ι O) ∉ W → ∃ c e : MRing ι O, e ∉ W ∧ c * f - e * g ∈ pointIdeal O x)
    {L L' : (∀ k, ι k) → AddSubgroup Ω} (hL : IsLine O x u a L) (hL' : IsLine O x u' a' L')
    {s : ∀ k, ι k} (hs : mseg x s ≠ 0) {v : Ω} (hv : v ∈ L s) :
    ∃ n : ℕ, algebraMap O Ω ϖ ^ n • v ∈ L' s := by sorry
