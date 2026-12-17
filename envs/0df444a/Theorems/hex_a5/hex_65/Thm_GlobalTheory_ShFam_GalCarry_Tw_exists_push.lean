-- Prove2me | Theorems.hex_a5.hex_65.Thm_GlobalTheory_ShFam_GalCarry_Tw_exists_push
-- name    : GlobalTheory.ShFam.GalCarry.Tw.exists_push
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:14:41.358501+00:00
-- url     : https://prove2.me/theorems/a5659fed-aa75-58b7-8dc7-cba7626d6b8f
-- title:
--   Tw: exists push
-- statement:
--   The Tw construction uses the exists push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L226-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L226-L235

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_BundleExt_exists_push
import Theorems.hex_6f.hex_5f.Thm_GlobalTheory_GlueTwoLB_exists_push
import Theorems.hex_7a.hex_c3.Thm_GlobalTheory_LBPush_exists_push
import Theorems.hex_33.hex_ca.Thm_GlobalTheory_PointUnif_exists_push
import Theorems.hex_5d.hex_18.Thm_GlobalTheory_RigidSections_exists_push
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_ThetaLocal_exists_push
import Theorems.hex_dc.hex_9e.Thm_GlobalTheory_UnitSec_exists_push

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
variable {R : Type} [CommRing R] {φ φ' : c.F →+* R} {x x' : Sp R ⟶ Z.X}

theorem GlobalTheory.ShFam.GalCarry.Tw.exists_push (f : EigFrame Z φ x) (hφ : φ' = φ) (hx : x' = x ≫ T.ρ.hom) :
    ∃ f' : EigFrame Z φ' x', T.Push f f' := by sorry
