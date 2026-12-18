-- Prove2me | Theorems.hex_b5.hex_c9.Thm_GlobalTheory_USep_Coords_coords_scalar
-- name    : GlobalTheory.USep.Coords.coords_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:23:36.213262+00:00
-- url     : https://prove2.me/theorems/b5c918c7-6d29-5a42-a23e-1aba36cee0ed
-- title:
--   Coords: coords scalar
-- statement:
--   The Coords construction uses the coords scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionCoordinatesScalarMulSubfieldValued.lean#L134-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionCoordinatesScalarMulSubfieldValued.lean#L134-L208

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Definitions.hex_c6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordinatesScalarMulSubfieldValued
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
open GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.Coords
open GlobalTheory GlobalTheory.UT.SymFrame GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank GlobalTheory.CoordSep GlobalTheory.UT.CoefBasic
open GlobalTheory.TorusExt GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.ConjPt
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem GlobalTheory.USep.Coords.coords_scalar [IsLocalRing V] [IsNoetherianRing V] [IsIntegrallyClosed V] (D : DegPre V) {m : ℕ} (hm : 1 ≤ m)
    {X C : Type} [AddCommGroup X] (e : X ≃+ D.X) (u : X → C → V) (mo : X → V) (a : D.X)
    (hmo : mo (e.symm (m • a)) ≠ 0) (c₀ : C) (hu : IsUnit (u (e.symm (m • a)) c₀))
    (hT : IsThetaTerms D (m ^ 2) e (fun mu c => u mu c * mo mu))
    {K : Type} [Field K] [IsAlgClosed K] (ev : V →+* K) (k₀ : Subfield K) [IsAlgClosed k₀]
    (hr : ∀ c, ∃ r ∈ k₀, ev (u (e.symm (m • a)) c) = r * ev (u (e.symm (m • a)) c₀))
    {I : Type} (y : I → (Over.mk (spMap ev) ⟶ D.P.A)) (hy : ∀ i, y i ^ m ^ 2 = 1) (v : I → K)
    (H : GlobalTheory.Ex.IsCoordPt D.P m y (toUnit _ ≫ D.c a) (fun i => GlobalTheory.Ex.fnOf (v i))) :
    ∃ (l : K) (r : I → K), (∀ i, r i ∈ k₀) ∧ ∀ i, v i = l * r i := by sorry
