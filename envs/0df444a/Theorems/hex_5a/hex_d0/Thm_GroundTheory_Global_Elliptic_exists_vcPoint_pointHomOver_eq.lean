-- Prove2me | Theorems.hex_5a.hex_d0.Thm_GroundTheory_Global_Elliptic_exists_vcPoint_pointHomOver_eq
-- name    : GroundTheory.Global.Elliptic.exists_vcPoint_pointHomOver_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:01:05.27624+00:00
-- url     : https://prove2.me/theorems/5ad03b4b-3112-5f03-bc0a-41c7bf047f49
-- title:
--   Elliptic: exists vc Point point Hom Over eq
-- statement:
--   The Elliptic construction uses the exists vc Point point Hom Over eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L115-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L115-L269

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius
import Theorems.hex_85.hex_1b.Thm_GroundTheory_Global_IsShortForm_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
  GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K] {L : IntermediateField K ℂ} [NumberField L]
set_option maxHeartbeats 1000000
include hK

theorem GroundTheory.Global.Elliptic.exists_vcPoint_pointHomOver_eq (𝔭 : HeightOneSpectrum (𝓞 K))
    (hv : (Ideal.absNorm 𝔭.asIdeal).Prime) (h5 : 5 ≤ Ideal.absNorm 𝔭.asIdeal)
    (𝔓 : HeightOneSpectrum (𝓞 L)) [𝔓.asIdeal.LiesOver 𝔭.asIdeal]
    {τ : L ≃ₐ[K] L} (hτ : IsArithFrobAt (𝓞 K) τ 𝔓.asIdeal)
    {A : WeierstrassCurve L} [A.IsElliptic]
    (hEA : Nonempty (isogEnd (A.baseChange ℂ) ≃+* 𝓞 K))
    (hEA' : Nonempty (isogEnd ((A.map (τ : L →+* L)).baseChange ℂ) ≃+* 𝓞 K))
    (φ : Isogeny A (A.map (τ : L →+* L)))
    (hφ : (homConstSet (A.baseChange ℂ) ((A.map (τ : L →+* L)).baseChange ℂ) : Set ℂ) =
      (algebraMap L ℂ (invConst φ) * ·) ''
        idealLattice (algebraMap K ℂ) (𝔭.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
    {W : WeierstrassCurve (localizationAt L 𝔓)} [W.IsElliptic]
    (hW : W.map (algebraMap (localizationAt L 𝔓) L) = A) [W.IsShortNF]
    (ha₄ : W.a₄ = 0 ∨ IsUnit W.a₄) (ha₆ : W.a₆ = 0 ∨ IsUnit W.a₆)
    {ζ₁₂ : L} (hζ : IsPrimitiveRoot ζ₁₂ 12) {m : ℕ} (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal) :
    ∃ (D : VariableChange L) (hD : D • A.map (τ : L →+* L) = A.map (τ : L →+* L)),
      ∀ t : A.toAffine.Point, m • t = 0 →
        pointHomOver ℂ φ t = vcPoint D hD (pointMapRing (τ : L →+* L) A t) := by sorry
