-- Prove2me | Theorems.hex_5c.hex_e9.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_exists_factor__038e550c21d7
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_exists_factor__038e550c21d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:28.45147+00:00
-- url     : https://prove2.me/theorems/5ce9affc-f00b-5a17-bdbc-3c6ce87d4724
-- title:
--   P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq exists factor  038e550c21d7: P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq exists factor  038e550c21d7
-- statement:
--   The P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq exists factor  038e550c21d7 construction uses the P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq exists factor  038e550c21d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameFinal.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameFinal.lean#L23-L31

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_53.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecFracExt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ea.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameFinal
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.PtEq
set_option backward.isDefEq.respectTransparency false

theorem P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_exists_factor__038e550c21d7 {O' R Ω C : Type} [CommRing O'] [CommRing R] [CommRing Ω] [CommRing C] (g : O' →+* Ω)
    (cl : O' →+* C) (hg : Function.Injective g) (φ : R →+* Ω) (ψ : R →+* C)
    (h : ∀ r, ∃ s, g s = φ r ∧ cl s = ψ r) : ∃ θ : R →+* O', g.comp θ = φ ∧ cl.comp θ = ψ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Rec».«FinRd».«Roots».«PtEq».«exists_factor'» := P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_exists_factor__038e550c21d7
