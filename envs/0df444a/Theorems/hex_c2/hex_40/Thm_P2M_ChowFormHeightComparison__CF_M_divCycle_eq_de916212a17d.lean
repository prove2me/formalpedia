-- Prove2me | Theorems.hex_c2.hex_40.Thm_P2M_ChowFormHeightComparison__CF_M_divCycle_eq_de916212a17d
-- name    : P2M_ChowFormHeightComparison__CF_M_divCycle_eq_de916212a17d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:51:42.841231+00:00
-- url     : https://prove2.me/theorems/c240ea82-280b-5e39-9fcb-964c805def0c
-- title:
--   P2 M Chow Form Height Comparison  CF M div Cycle eq de916212a17d: P2 M Chow Form Height Comparison  CF M div Cycle eq de916212a17d
-- statement:
--   The P2 M Chow Form Height Comparison  CF M div Cycle eq de916212a17d construction uses the P2 M Chow Form Height Comparison  CF M div Cycle eq de916212a17d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L130-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IsProjPrimeOfRelComps.lean#L130-L161

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))
variable {P : Ideal (MvPolynomial (Fin m) (𝓞 K))} {u : Fin m → 𝓞 K} {ι : Type} {S : Finset ι}
  {Pt : ι → Ideal (MvPolynomial (Fin m) (𝓞 K))} {μ : ι → ℤ}
open Classical

theorem P2M_ChowFormHeightComparison__CF_M_divCycle_eq_de916212a17d (hi : Function.Injective Pt)
    (hS : ∀ W, W ∈ relComps (P ⊔ Ideal.span {linForm u}) ↔ ∃ z ∈ S, Pt z = W)
    (hμ : ∀ z ∈ S, μ z = localMult (P ⊔ Ideal.span {linForm u}) (Pt z)) (hμ0 : ∀ z ∈ S, μ z ≠ 0) :
    (∀ z ∈ S, (Pt z).comap CC = ⊥ → (Pt z).map φ ∈ (divCycle (P.map φ) fun j => (u j : K)).support) ∧
    ∀ F : Ideal (MvPolynomial (Fin m) K) → ℝ,
      ∑ W ∈ (divCycle (P.map φ) fun j => (u j : K)).support, ((divCycle (P.map φ) fun j => (u j : K)) W : ℝ) * F W =
        ∑ z ∈ S with (Pt z).comap CC = ⊥, (μ z : ℝ) * F ((Pt z).map φ) := by sorry

alias «ChowFormHeightComparison₂».«CF».«M».«divCycle_eq» := P2M_ChowFormHeightComparison__CF_M_divCycle_eq_de916212a17d
