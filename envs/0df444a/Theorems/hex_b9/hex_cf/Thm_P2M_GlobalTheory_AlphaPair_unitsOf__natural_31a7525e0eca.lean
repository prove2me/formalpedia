-- Prove2me | Theorems.hex_b9.hex_cf.Thm_P2M_GlobalTheory_AlphaPair_unitsOf__natural_31a7525e0eca
-- name    : P2M_GlobalTheory_AlphaPair_unitsOf__natural_31a7525e0eca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:05:18.056235+00:00
-- url     : https://prove2.me/theorems/b9cf857b-52ed-50e7-806f-a49ecc276c63
-- title:
--   P2 M Global Theory Alpha Pair units Of  natural 31a7525e0eca: P2 M Global Theory Alpha Pair units Of  natural 31a7525e0eca
-- statement:
--   The P2 M Global Theory Alpha Pair units Of  natural 31a7525e0eca construction uses the P2 M Global Theory Alpha Pair units Of  natural 31a7525e0eca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/AlphaPHomomorphismCubicalWeilTrivialRationalTors.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/AlphaPHomomorphismCubicalWeilTrivialRationalTors.lean#L26-L30

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_f9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOneStatement
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPHomomorphismCubicalWeilTrivialRationalTors
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair

theorem P2M_GlobalTheory_AlphaPair_unitsOf__natural_31a7525e0eca {S : Scheme.{0}} {Ω : Type} [Field Ω] (s : Sp Ω ⟶ S) {A B : Type} [CommRing A]
    [Algebra Ω A] [CommRing B] [Algebra Ω B] (f : A →ₐ[Ω] B) (ζ : Γ((overAt s A).left, ⊤)ˣ) :
    unitsOfΓ s B (Units.map (homAt s f).left.appTop.hom.toMonoidHom ζ) = Units.map (f : A →* B) (unitsOfΓ s A ζ) := by sorry

alias «GlobalTheory».«AlphaPair».«unitsOfΓ_natural» := P2M_GlobalTheory_AlphaPair_unitsOf__natural_31a7525e0eca
