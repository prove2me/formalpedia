-- Prove2me | Theorems.hex_d4.hex_43.Thm_GlobalTheory_ShFam_GalCarry_exists_tw
-- name    : GlobalTheory.ShFam.GalCarry.exists_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:53:44.387333+00:00
-- url     : https://prove2.me/theorems/d4439bb0-2c4c-581e-89eb-88c02b277c6d
-- title:
--   Gal Carry: exists tw
-- statement:
--   The Gal Carry construction uses the exists tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L123-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializationMapCompUniversalSection.lean#L123-L131

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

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

theorem GlobalTheory.ShFam.GalCarry.exists_tw {Y : Model Xo c β} {T : TorModel Y} (h : IsStable T) (s : E ≃ₐ[ℚ] E) (σ : 𝓞 E ≃+* 𝓞 E)
    (hs : ∀ a : 𝓞 E, ((σ a : 𝓞 E) : E) = s a) (hw : σ H.w0 = H.w0) (r : Xo.XF c ≅ Xo.XF c)
    (ν : TwMap σ T.Z.oF.t T.Z.oF.t r.hom) (hr : r.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ τ : Tw T.Z, τ.s = s := by sorry
