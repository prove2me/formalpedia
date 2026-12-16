-- Prove2me | Theorems.hex_50.hex_51.Thm_P2M_GlobalTheory_ShFam_GalCarry_Tw_pt___3d123940b38e
-- name    : P2M_GlobalTheory_ShFam_GalCarry_Tw_pt___3d123940b38e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:15:37.868987+00:00
-- url     : https://prove2.me/theorems/50515a0e-0a3d-5b86-b25f-de1c6ae9c91f
-- title:
--   P2 M Global Theory Sh Fam Gal Carry Tw pt   3d123940b38e: P2 M Global Theory Sh Fam Gal Carry Tw pt   3d123940b38e
-- statement:
--   The P2 M Global Theory Sh Fam Gal Carry Tw pt   3d123940b38e construction uses the P2 M Global Theory Sh Fam Gal Carry Tw pt   3d123940b38e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L340-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L340-L341

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.ShFam.GalCarry.Tw
variable {Z : Model Xo c β} (T : Tw Z)
variable {σ : c.F →+* ℂ}

theorem P2M_GlobalTheory_ShFam_GalCarry_Tw_pt___3d123940b38e (y : CxPts (genStr Z) σ) : (T.pt y).1 ≫ genι Z = (y.1 ≫ genι Z) ≫ T.ρ.hom := by sorry

alias «GlobalTheory».«ShFam».«GalCarry».«Tw».«pt_ι» := P2M_GlobalTheory_ShFam_GalCarry_Tw_pt___3d123940b38e
