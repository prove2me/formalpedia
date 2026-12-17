-- Prove2me | Theorems.hex_d0.hex_55.Thm_GlobalTheory_ShFam_GalCarry_valAt_map
-- name    : GlobalTheory.ShFam.GalCarry.valAt_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:18:46.604925+00:00
-- url     : https://prove2.me/theorems/d05572e8-e061-53b6-a8e6-754a21625a27
-- title:
--   Gal Carry: val At map
-- statement:
--   The Gal Carry construction uses the val At map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L75-L81

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
attribute [local instance] Over.cartesianMonoidalCategory
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y Y' : Var F}
omit [NumberField F]

theorem GlobalTheory.ShFam.GalCarry.valAt_map {f : Y.X ⟶ Y'.X} {ψ : Y'.Fn →+* Y.Fn} (h : genericPt Y ≫ f = spMap ψ ≫ genericPt Y') {K : Type}
    [Field K] (p : Sp K ⟶ Y.X) {a : Y'.Fn} (ha : RegAt (below (p ≫ f)) a) : valAt p (ψ a) = valAt (p ≫ f) a := by sorry
