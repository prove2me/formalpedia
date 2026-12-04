-- Prove2me | Theorems.hex_4c.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Fl_GInf_tan_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.GInf.tan_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:07:29.060496+00:00
-- url     : https://prove2.me/theorems/4cbf8aeb-7195-5197-8787-5ddf6e3bd48c
-- title:
--   GInf: tan iff
-- statement:
--   The GInf construction uses the tan iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPeriodProduct.lean#L107-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPeriodProduct.lean#L107-L131

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_8d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSquareOfFamilyStatement
import Definitions.hex_fb.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombinationStatement
import Definitions.hex_68.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullbackStatement
import Definitions.hex_9d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualBasisHermitianSumStatement
import Definitions.hex_cd.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSqBaseChangeStatement
import Definitions.hex_b1.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPeriodProduct
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_f6.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.GInf
variable {S : Scheme.{0}} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.GInf.tan_iff {S S' : Scheme.{0}} {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} (m : SABMap t' t f)
    {x' : Sp R ⟶ S'} {x : Sp R ⟶ S} (hx : x = x' ≫ f) (v' : epsAt x' ⟶ t'.G) (v : epsAt x ⟶ t.G)
    (h : v.left = v'.left ≫ m.φ) : IsTanAt t'.G x' v' ↔ IsTanAt t.G x v := by sorry
