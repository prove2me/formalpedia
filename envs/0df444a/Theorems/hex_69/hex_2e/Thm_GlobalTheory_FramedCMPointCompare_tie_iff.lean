-- Prove2me | Theorems.hex_69.hex_2e.Thm_GlobalTheory_FramedCMPointCompare_tie_iff
-- name    : GlobalTheory.FramedCMPointCompare.tie_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:00:59.341254+00:00
-- url     : https://prove2.me/theorems/692eb749-9f9f-56b0-ad4a-1994e57ceb99
-- title:
--   Framed CMPoint Compare: tie iff
-- statement:
--   The Framed CMPoint Compare construction uses the tie iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L164-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L164-L197

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l}
variable {Dw : Datum H} {Xo : Moduli Dw l}

theorem GlobalTheory.FramedCMPointCompare.tie_iff (o : IndefiniteRowSideFullHecke.LatticeLetterSources.CMObj Dw c) :
    letI := H.starRing
    ∀ (y : FrPt Xo c o.K₁) (eY : o.xB.P.A ≅ Over.mk (gxSnd y.x)),
    (IsGrpPullback o.xB.P.A Xo.univ.t.G y.x (eY.hom.left ≫ gxFst y.x) ∧
    (∃ (he : eSec o.xB.P.A ≫ eY.hom.left ≫ gxFst y.x = y.x ≫ eSec Xo.univ.t.G)
      (wP : LB.Iso o.xB.P.L (Xo.univ.t.PP.L.pull (eY.hom.left ≫ gxFst y.x)))
      (w : LB.Iso o.xB.P.L ((PPx y.x).pull eY.hom.left)) (s' : LB.Sec ((PPx y.x).pull eY.hom.left)),
      wP.IsGen ∧ LB.Gen.Maps (LB.linCombIso wP (K := PUnit) (fun _ => eSec o.xB.P.A) (fun _ => 1)) o.xB.rig
        (rigPullOf (eY.hom.left ≫ gxFst y.x) y.x he Xo.univ.t.PP.L Xo.univ.t.PP.rig) ∧
      w.IsGen ∧ PullSec eY.hom.left y.s s' ∧ IsoMaps w o.xB.th s' ∧
      ∀ (a : (Xo.univ.t.PP.L.pull (eY.hom.left ≫ gxFst y.x)).ι) (b : ((PPx y.x).pull eY.hom.left).ι)
        (i : o.xB.P.L.ι) (pt : o.xB.P.A.left),
        pt ∈ (Xo.univ.t.PP.L.pull (eY.hom.left ≫ gxFst y.x)).U a → pt ∈ ((PPx y.x).pull eY.hom.left).U b →
        pt ∈ o.xB.P.L.U i →
        gm (𝟙 _) pt _ (wP.s (a, i)) =
          gm (eY.hom.left ≫ gxFst y.x) pt _ (Xo.univ.t.PP.L.g (a ⟨⟩) (b ⟨⟩ 0)) * gm (𝟙 _) pt _ (w.s (b, i))) ∧
    (∀ a : 𝓞 E, ∃ α : o.xB.P.A ⟶ o.xB.P.A, α.left ≫ o.φB = o.φB ≫ (o.oa.act a).left ∧
      (α ≫ eY.hom).left ≫ gxFst y.x = eY.hom.left ≫ gxFst y.x ≫ (Xo.univ.t.act.act a).left)) ↔
    IndefiniteRowSideFullHecke.LatticeLetterSources.IsTie o y (eY.hom.left ≫ gxFst y.x) := by sorry
