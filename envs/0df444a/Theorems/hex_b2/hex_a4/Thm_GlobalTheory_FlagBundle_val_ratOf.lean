-- Prove2me | Theorems.hex_b2.hex_a4.Thm_GlobalTheory_FlagBundle_val_ratOf
-- name    : GlobalTheory.FlagBundle.val_ratOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:13:22.92048+00:00
-- url     : https://prove2.me/theorems/b2a44d36-0380-506f-850e-69486b332efe
-- title:
--   Flag Bundle: val rat Of
-- statement:
--   The Flag Bundle construction uses the val rat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValRSpMapFromSpecStalk.lean#L317-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValRSpMapFromSpecStalk.lean#L317-L325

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

theorem GlobalTheory.FlagBundle.val_ratOf {y : Y.X} {K : Type} [Field K] (ψ : Y.X.presheaf.stalk y →+* K) (a : Y.X.presheaf.stalk y) :
    (ratOf Y).val (spMap ψ ≫ Y.X.fromSpecStalk y) (algebraMap _ Y.X.functionField a) = ψ a := by sorry
