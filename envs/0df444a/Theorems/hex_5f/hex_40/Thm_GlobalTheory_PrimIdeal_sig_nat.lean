-- Prove2me | Theorems.hex_5f.hex_40.Thm_GlobalTheory_PrimIdeal_sig_nat
-- name    : GlobalTheory.PrimIdeal.sig_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:13:44.678638+00:00
-- url     : https://prove2.me/theorems/5f40e290-4487-553e-90a7-af26f634fb96
-- title:
--   Prim Ideal: sig nat
-- statement:
--   The Prim Ideal construction uses the sig nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoefficientExtensionH2Class.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoefficientExtensionH2Class.lean#L83-L88

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoefficientExtensionH2Class
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PrimIdeal
variable {R : Type} [CommRing R] (I : Ideal R)
variable (B : Type) [CommRing B] [Algebra R B]
variable {B} {B' : Type} [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')

theorem GlobalTheory.PrimIdeal.sig_nat (x : TrivSqZeroExt R I ⊗[R] B) :
    sig I B' (extHom (TrivSqZeroExt R I) φ x) = φ (sig I B x) := by sorry
