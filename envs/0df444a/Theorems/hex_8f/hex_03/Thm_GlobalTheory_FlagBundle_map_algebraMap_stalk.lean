-- Prove2me | Theorems.hex_8f.hex_03.Thm_GlobalTheory_FlagBundle_map_algebraMap_stalk
-- name    : GlobalTheory.FlagBundle.map_algebraMap_stalk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:13:22.924238+00:00
-- url     : https://prove2.me/theorems/8f0320ed-0ba5-51e2-8fc2-5c2c8bcc6501
-- title:
--   Flag Bundle: map algebra Map stalk
-- statement:
--   The Flag Bundle construction uses the map algebra Map stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValRSpMapFromSpecStalk.lean#L331-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValRSpMapFromSpecStalk.lean#L331-L337

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
variable (Y : GlobalTheory.ProjVar.Var F)
variable {Y}

theorem GlobalTheory.FlagBundle.map_algebraMap_stalk {B : GlobalTheory.ProjVar.Var F} {φ : B.Fn →ₐ[F] Y.Fn} {f : Y.X ⟶ B.X}
    (h : (ratOf B).IsHom (ratOf Y) φ f) (y : Y.X) (a : B.X.presheaf.stalk (f y)) :
    φ (algebraMap _ B.X.functionField a) = algebraMap _ Y.X.functionField ((f.stalkMap y).hom a) := by sorry
