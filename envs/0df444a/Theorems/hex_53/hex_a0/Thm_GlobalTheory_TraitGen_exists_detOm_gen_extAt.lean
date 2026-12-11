-- Prove2me | Theorems.hex_53.hex_a0.Thm_GlobalTheory_TraitGen_exists_detOm_gen_extAt
-- name    : GlobalTheory.TraitGen.exists_detOm_gen_extAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:52:12.552639+00:00
-- url     : https://prove2.me/theorems/53a0fee0-ed01-53d5-a776-074099b700ea
-- title:
--   Trait Gen: exists det Om gen ext At
-- statement:
--   The Trait Gen construction uses the exists det Om gen ext At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcPolarization.lean#L154-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcPolarization.lean#L154-L174

import Mathlib
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtAt
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_89.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntStepZero
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPolarization
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d0.hex_61.Thm_GlobalTheory_DRFlag_basPull_apply
import Theorems.hex_05.hex_35.Thm_GlobalTheory_DRFlag_basPull_repr
import Theorems.hex_1b.hex_f4.Thm_GlobalTheory_DRFlag_exists_affine_basis
import Theorems.hex_38.hex_04.Thm_GlobalTheory_DRFlag_tanPull_tanPull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory.FlagMod GlobalTheory.Reg GlobalTheory.PolFin
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.DRFlag (basPull basPull_apply basPull_repr tanPull_tanPull exists_affine_basis)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β} {S : Type} [CommRing S]

theorem GlobalTheory.TraitGen.exists_detOm_gen_extAt {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {t : SAB H (Sp R)}
    {u : SAB H (Sp (FractionRing R))} {x : Sp (FractionRing R) ⟶ Z.X} (hu : IsProper u.G.hom)
    (aT : SABMap u t (jK R)) (aC : SABMap u Z.t x) :
    ∃ e : LB.Gen ((detOm Z).pull x), e.IsGen ∧ ExtAt (detOm Z) x e := by sorry
