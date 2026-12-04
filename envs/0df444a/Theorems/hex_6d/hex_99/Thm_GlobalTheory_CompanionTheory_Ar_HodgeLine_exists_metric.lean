-- Prove2me | Theorems.hex_6d.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_exists_metric
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeLine.exists_metric
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:47:57.05858+00:00
-- url     : https://prove2.me/theorems/6d9927b0-7894-508a-8073-ff3cd8adf110
-- title:
--   Hodge Line: exists metric
-- statement:
--   The Hodge Line construction uses the exists metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptFlagXdeg.lean#L355-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptFlagXdeg.lean#L355-L397

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlagStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLine
open scoped ComplexConjugate
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
open HodgeCpt GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {cf : Coeff l} {O : Type} [CommRing O] {β : O →+* cf.F} {Y : Model Xo cf β} {S : Finset ℕ}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} {𝔐 : HodgeCpt Y S y}

theorem GlobalTheory.CompanionTheory.Ar.HodgeLine.exists_metric (hβ : Function.Injective β) (Fl : 𝔐.Flag) {xdeg : CMType H × Fin (D.p + D.q) → K → ℤ}
    {e : CMType H × Fin (D.p + D.q) → Ω} (hR : Fl.RootLines xdeg e) (r : CMType H × Fin (D.p + D.q))
    {z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X} {w : (Σ k, J k) → ℂ} (hw : CoordsAt 𝔐.ξ y z w) (hi : 𝔐.Interior z) :
    ∃ h, Good Fl r (xdeg r) (e r) z w h ∧ ∃ (t : Ω) (ν : ℝ), 0 < ν ∧
      𝔐.M.IsGrNorm 𝔐.t.PP.L (𝔐.V (rootIdx D r).1) (Fl.b (rootIdx D r).1) (rootIdx D r).2 z t ν := by sorry
