-- Prove2me | Theorems.hex_9b.hex_80.Thm_GlobalTheory_CompanionTheory_TowerNI_ni_of_basis
-- name    : GlobalTheory.CompanionTheory.TowerNI.ni_of_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:45:21.29572+00:00
-- url     : https://prove2.me/theorems/9b805562-3ee8-5d02-bd52-6570f2e70ddf
-- title:
--   Tower NI: ni of basis
-- statement:
--   The Tower NI construction uses the ni of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemMapBasis.lean#L100-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemMapBasis.lean#L100-L156

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI
variable {b : Base} {L : b.Fun} {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* b.R)

theorem GlobalTheory.CompanionTheory.TowerNI.ni_of_basis {ρ : ℕ → ℕ} (hρ : Slow ρ) (μ : Λ₀) (hμ : c μ ∈ b.I) {d : ℕ}
    {ι₁ ι₂ : SingleObj (Gam d) ⥤ Thick L} (θ : ι₁ ⟶ ι₂) {ι E : Type} [CommRing E]
    [Algebra (ι₁.obj (SingleObj.star _)).B E]
    (bb : Module.Basis ι (ι₁.obj (SingleObj.star _)).B E) (a₀ : ι) (hb₀ : bb a₀ = 1)
    (e₀ : E →+* (ι₂.obj (SingleObj.star _)).B) (he₀ : Function.Bijective e₀)
    (hθ : ∀ z, e₀ (algebraMap _ E z) = Thick.Hom.φ (θ.app (SingleObj.star _)) z)
    (χ : Gam d → ι → Λ₀) (hχ : ∀ g, χ g a₀ = 1)
    (heig : ∀ (g : Gam d) a, Thick.Hom.φ (ι₂.map (X := SingleObj.star _) (Y := SingleObj.star _) g) (e₀ (bb a)) =
      (ι₂.obj (SingleObj.star _)).i (c (χ g a)) * e₀ (bb a))
    (𝔞 : ℕ → Ideal b.R)
    (h𝔞₁ : ∀ r, (ι₁.obj (SingleObj.star _)).pdPow r = (𝔞 r).map (ι₁.obj (SingleObj.star _)).i)
    (h𝔞₂ : ∀ r, (ι₂.obj (SingleObj.star _)).pdPow r = (𝔞 r).map (ι₂.obj (SingleObj.star _)).i)
    (hflat : (ι₁.obj (SingleObj.star _)).i.Flat)
    (hmove : ∀ (k : Fin d) z, Thick.Hom.φ (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k)) z - z ∈
      Ideal.span {(ι₁.obj (SingleObj.star _)).i (c μ)})
    (htw : ∀ a, a ≠ a₀ → ∃ (k : Fin d) (w ξ : b.R), c μ = (c (χ (gen k) a) - 1) * w * ξ ∧ IsNilpotent ξ ∧
      ∀ r, Ideal.span {ξ} * 𝔞 (ρ r) ≤ 𝔞 (ρ (r + 1))) :
    Nonempty (NI (Polynomial.X : Polynomial ℤ) (Functor.whiskerRight θ (pdFlt L c ρ hρ μ hμ).rees)) := by sorry
