-- Prove2me | Theorems.hex_96.hex_2d.Thm_GlobalTheory_FramedCMPointCompare_reading_iff
-- name    : GlobalTheory.FramedCMPointCompare.reading_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:00:59.111582+00:00
-- url     : https://prove2.me/theorems/962df347-637a-54dd-82b2-186fb2e905d0
-- title:
--   Framed CMPoint Compare: reading iff
-- statement:
--   The Framed CMPoint Compare construction uses the reading iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L21-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L21-L86

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {X X' Y : Scheme.{0}}

theorem GlobalTheory.FramedCMPointCompare.reading_iff {L : LB X} (hL : L.IsLB) {L' : LB X'} (g : X' ⟶ Y) (φ : Y ⟶ X)
    (wP : LB.Iso L' (L.pull (g ≫ φ))) (hw : wP.IsGen) (hL' : L'.IsLB) (th : LB.Sec L')
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1))) :
    (∃ (w : LB.Iso L' ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g))
      (s' : LB.Sec ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g)),
      w.IsGen ∧ PullSec g s s' ∧ IsoMaps w th s' ∧
      ∀ (a : (L.pull (g ≫ φ)).ι) (b : ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g).ι)
        (i : L'.ι) (pt : X'), pt ∈ (L.pull (g ≫ φ)).U a →
        pt ∈ ((LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).pull g).U b → pt ∈ L'.U i →
        gm (𝟙 _) pt _ (wP.s (a, i)) = gm (g ≫ φ) pt _ (L.g (a ⟨⟩) (b ⟨⟩ 0)) * gm (𝟙 _) pt _ (w.s (b, i))) ↔
    ∃ s₁ : LB.Sec (L.pull (g ≫ φ)), IsoMaps wP th s₁ ∧
      ∀ j, ∃ h : (L.pull (g ≫ φ)).U j ≤
          g ⁻¹ᵁ (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)).U (fun _ => j PUnit.unit),
        s₁.f j = (g.appLE _ _ h).hom (s.f (fun _ => j PUnit.unit)) := by sorry
