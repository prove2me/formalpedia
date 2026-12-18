-- Prove2me | Theorems.hex_9d.hex_e3.Thm_UpperTheory_tangent_models_compat
-- name    : UpperTheory.tangent_models_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:51:39.648234+00:00
-- url     : https://prove2.me/theorems/9de327af-4fe1-5746-97eb-7c1fb62790b6
-- title:
--   Upper Theory: tangent models compat
-- statement:
--   The Upper Theory construction uses the tangent models compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TangentModelsCompat.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TangentModelsCompat.lean#L11-L31

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_84.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentModelsCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.tangent_models_compat :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O₁ O₂ : Type) [CommRing O₁] [CommRing O₂] (β₁ : O₁ →+* c.F) (β₂ : O₂ →+* c.F) (Z₁ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β₁) (Z₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β₂) (R : Type) [CommRing R] (y : Sp R ⟶ Xo.XF c) (v₁ : Sp (DualNumber R) ⟶ Z₁.t.G.left) (v₂ : Sp (DualNumber R) ⟶ Z₂.t.G.left), Transp Z₁ Z₂ y v₁ v₂ → (∀ v₁' : Sp (DualNumber R) ⟶ Z₁.t.G.left, Transp Z₁ Z₂ y v₁' v₂ → v₁' = v₁) ∧ ∀ (R' : Type) [CommRing R'] (χ : R →+* R'), Transp Z₁ Z₂ (spMap χ ≫ y) (spMap (dualMap χ) ≫ v₁) (spMap (dualMap χ) ≫ v₂) := by sorry
