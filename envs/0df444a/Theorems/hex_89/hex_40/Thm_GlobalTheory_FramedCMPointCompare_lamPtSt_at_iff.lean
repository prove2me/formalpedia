-- Prove2me | Theorems.hex_89.hex_40.Thm_GlobalTheory_FramedCMPointCompare_lamPtSt_at_iff
-- name    : GlobalTheory.FramedCMPointCompare.lamPtSt_at_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:58:46.600512+00:00
-- url     : https://prove2.me/theorems/89406eae-de37-508d-9123-5f717801976b
-- title:
--   Framed CMPoint Compare: lam Pt St at iff
-- statement:
--   The Framed CMPoint Compare construction uses the lam Pt St at iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L286-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L286-L299

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
variable {D : D7}

theorem GlobalTheory.FramedCMPointCompare.lamPtSt_at_iff (T : Core D) (j : ℕ) (La : ℝ) :
    LamPtSt T j La ↔ (LawsCore T → InR D j →
      ∀ (k : (T.U j T.σ₀).Comp) (Xx : DataX D.host.E D.R.r) (hX : Xx.toData = (T.U j T.σ₀).X k),
        Xx.Λ = Submodule.span (𝓞 D.host.E) {v | ∃ a ∈ D.host.AA, ∃ u ∈ Xx.L', v = a • u} →
        ∀ (x₀ : ((T.U j T.σ₀).X k).dom) (lam : Fin D.R.r → Fin D.R.r → D.host.E),
          LamBasis Xx La (IndefiniteRowSideFullHecke.LatticeLetterSources.frameOf Xx hX x₀.1) lam →
          letI := T.Q.H.starRing
          ∃ (o : IndefiniteRowSideFullHecke.LatticeLetterSources.CMObj (T.Q.Dw j) T.Q.c) (L : IndefiniteRowSideFullHecke.LatticeLetterSources.LamLetters o) (σ₁ : o.K₁ →+* ℂ)
            (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (eY : o.xB.P.A.left ⟶ (T.Q.Xo j).univ.t.G.left),
            IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o L σ₁ y eY) := by sorry
