-- Prove2me | Theorems.hex_6c.hex_cc.Thm_GlobalTheory_ShFam_Horiz_per_cxOf
-- name    : GlobalTheory.ShFam.Horiz.per_cxOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:59:42.305155+00:00
-- url     : https://prove2.me/theorems/6cccdeba-cc06-56bb-8b6d-e6b62c0ffabc
-- title:
--   Horiz: per cx Of
-- statement:
--   The Horiz construction uses the per cx Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodUnfoldedFamilyPoint.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodUnfoldedFamilyPoint.lean#L16-L35

import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_25.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodUnfoldedFamilyPoint
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Horiz

theorem GlobalTheory.ShFam.Horiz.per_cxOf : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (σ : c.F →+* ℂ) (r g : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ r) (e : Fin g ≃ Letter Dw) (Fu : Fam Xo c σ e) (k : U.Comp) (i : Fin Fu.n) (y : (U.X k).dom) (Pm : (Fu.Di i).La →+ (Fin g → ℂ)), IsPeriod (Fu.Di i) (fun j => Formalism.L2.PjFree.relab c σ (e j).1) Pm → (U.un k y).x = Fu.u i Pm → (∀ τ (a : Fin (Dw.mult τ)), IsDerivAt0 (fun z => (Fu.ex i Pm z).left) (Pi.single (e.symm ⟨τ, a⟩) 1) ((U.un k y).u τ a)) → ∀ Q : (Fu.Di i).La →+ (Letter Dw → ℂ), (∀ v z, Q v z = Pm v (e.symm z)) → Per Fu (GlobalTheory.ShFam.Horiz.cxOf Z (U.un k y)) i Q := by sorry
