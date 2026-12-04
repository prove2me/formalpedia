-- Prove2me | Theorems.hex_b5.hex_e8.Thm_GlobalTheory_CompanionTheory_TowerAcr_finish
-- name    : GlobalTheory.CompanionTheory.TowerAcr.finish
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:18:31.134414+00:00
-- url     : https://prove2.me/theorems/b5e8fc5a-0d42-5622-b0cc-972978e61c96
-- title:
--   Tower Acr: finish
-- statement:
--   The Tower Acr construction uses the finish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootExtensionLift.lean#L81-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootExtensionLift.lean#L81-L144

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerAcr

theorem GlobalTheory.CompanionTheory.TowerAcr.finish {O R Λ : Type} [CommRing O] [CommRing R] [CommRing Λ] {a : O →+* R} {d : ℕ} {T : Fin d → R}
    {I : Ideal Λ} {κ : O →+* Λ ⧸ I} (𝓛 : Lift a T Λ I κ) {l n : ℕ} (hl : l.Prime) (hn : n ≠ 0)
    (X : RootExt l 𝓛.D 𝓛.t) (J : Ideal X.E) (hln : (l : X.E) ^ n = 0)
    (hJ : ∀ u ∈ J, u ^ l ∈ Ideal.span {(l : X.E)}) (hIJ : ∀ x ∈ I, algebraMap 𝓛.D X.E (𝓛.i x) ∈ J)
    (g' : R →+* X.E ⧸ J)
    (hg' : ∀ r z, Ideal.Quotient.mk (I.map 𝓛.i) z = 𝓛.j r → Ideal.Quotient.mk J (algebraMap 𝓛.D X.E z) = g' r)
    {P : Type} [CommRing P] (φ : 𝓛.D →+* P) (e' : P →+* X.E) (τ : Fin d → ℕ → P)
    (hτ : ∀ k m, τ k (m + 1) ^ l = τ k m) (h0 : ∀ k, φ (𝓛.t k) = τ k 0)
    (hi : ∀ x, e' (φ (𝓛.i x)) = algebraMap 𝓛.D X.E (𝓛.i x)) (hr : ∀ k m, e' (τ k m) - X.r k m ∈ J)
    (hD : ∀ r z, Ideal.Quotient.mk (I.map 𝓛.i) z = 𝓛.j r → Ideal.Quotient.mk J (e' (φ z)) = g' r)
    (e : X.E →+* P) (he : ∀ z, e (algebraMap 𝓛.D X.E z) = φ z) (her : ∀ k m, e (X.r k m) = τ k m) :
    ∀ x, e' (e x) = x := by sorry
