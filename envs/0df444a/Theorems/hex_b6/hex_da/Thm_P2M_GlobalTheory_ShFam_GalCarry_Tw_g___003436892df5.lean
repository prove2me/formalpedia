-- Prove2me | Theorems.hex_b6.hex_da.Thm_P2M_GlobalTheory_ShFam_GalCarry_Tw_g___003436892df5
-- name    : P2M_GlobalTheory_ShFam_GalCarry_Tw_g___003436892df5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:15:25.451689+00:00
-- url     : https://prove2.me/theorems/b6da5faa-f595-5d3e-a1d8-1c7cc4ea55f3
-- title:
--   P2 M Global Theory Sh Fam Gal Carry Tw g   003436892df5: P2 M Global Theory Sh Fam Gal Carry Tw g   003436892df5
-- statement:
--   The P2 M Global Theory Sh Fam Gal Carry Tw g   003436892df5 construction uses the P2 M Global Theory Sh Fam Gal Carry Tw g   003436892df5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L148-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L148-L148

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.ShFam.GalCarry.Tw
variable {Z : Model Xo c β} (T : Tw Z)

theorem P2M_GlobalTheory_ShFam_GalCarry_Tw_g___003436892df5 : T.g.hom ≫ genι Z = genι Z ≫ T.ρ.hom := by sorry

alias «GlobalTheory».«ShFam».«GalCarry».«Tw».«g_ι» := P2M_GlobalTheory_ShFam_GalCarry_Tw_g___003436892df5
