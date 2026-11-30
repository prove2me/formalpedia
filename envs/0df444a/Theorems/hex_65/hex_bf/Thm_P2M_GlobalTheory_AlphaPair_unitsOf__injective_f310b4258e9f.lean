-- Prove2me | Theorems.hex_65.hex_bf.Thm_P2M_GlobalTheory_AlphaPair_unitsOf__injective_f310b4258e9f
-- name    : P2M_GlobalTheory_AlphaPair_unitsOf__injective_f310b4258e9f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:55.604513+00:00
-- url     : https://prove2.me/theorems/65bf81b9-f545-47fc-b57b-41383fd68ad4
-- title:
--   P2 M Global Theory Alpha Pair units Of  injective f310b4258e9f: P2 M Global Theory Alpha Pair units Of  injective f310b4258e9f
-- statement:
--   The P2 M Global Theory Alpha Pair units Of  injective f310b4258e9f construction uses the P2 M Global Theory Alpha Pair units Of  injective f310b4258e9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/AlphaPHomomorphismCubicalWeilTrivialRationalTors.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/AlphaPHomomorphismCubicalWeilTrivialRationalTors.lean#L22-L24

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_f9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOneStatement
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPHomomorphismCubicalWeilTrivialRationalTors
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

theorem P2M_GlobalTheory_AlphaPair_unitsOf__injective_f310b4258e9f {S : Scheme.{0}} {Ω : Type} [Field Ω] (s : Sp Ω ⟶ S) (A : Type) [CommRing A]
    [Algebra Ω A] : Function.Injective (unitsOfΓ s A) := by sorry

alias «GlobalTheory».«AlphaPair».«unitsOfΓ_injective» := P2M_GlobalTheory_AlphaPair_unitsOf__injective_f310b4258e9f
