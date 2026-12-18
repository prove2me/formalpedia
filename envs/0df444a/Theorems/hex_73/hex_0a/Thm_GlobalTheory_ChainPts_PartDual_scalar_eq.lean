-- Prove2me | Theorems.hex_73.hex_0a.Thm_GlobalTheory_ChainPts_PartDual_scalar_eq
-- name    : GlobalTheory.ChainPts.PartDual.scalar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:56:55.901919+00:00
-- url     : https://prove2.me/theorems/730aaa1e-f1ba-5006-9229-6517f88aac38
-- title:
--   Part Dual: scalar eq
-- statement:
--   The Part Dual construction uses the scalar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelEmbeddingDecompUnique.lean#L218-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalModelEmbeddingDecompUnique.lean#L218-L236

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
import Definitions.hex_56.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelEmbeddingDecompUnique
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_e9.hex_cb.Thm_GlobalTheory_ThetaCoord_scalar_eq
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open GlobalTheory.Twist (resM app_resM resM_resM resM_smul sec_ext_of_cover resM_self)
open scoped Classical
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PartDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.ChainPts.PartDual.scalar_eq (Z : LocM.Mdl Y i₀) [IsDiscreteValuationRing (Z.i.c.V W)] {B : Vert.Model (Z.i.c.V W)} (h : B.X ⟶ Z.X)
    (hh : h ≫ Z.s = B.str) (a : Fin Z.m) {n : ℕ} (b : Fin n → 𝓞 E) (cf : Fin n → Z.i.c.V W) (ev : 𝓞 E →+* Z.i.c.V W)
    (τ : E →+* ℂ) (hev : ∀ x, ((ev x : Z.i.c.V W) : Z.i.c.F) = embK Z.i.c (conjEmb τ) x) {q q' : Prop} {dq : Decidable q}
    {dq' : Decidable q'} (hq : q ↔ q') (hcf : ∑ k, cf k * ev (b k) = if q' then 1 else 0) :
    ∑ k, restrictGlobal B.X (h ⁻¹ᵁ (Z.U a).1) (B.const (cf k)) *
      (h.app (Z.U a).1).hom (Z.alg a (embK Z.i.c τ (if true then H.bar (b k) else b k))) = if q then 1 else 0 := by sorry
