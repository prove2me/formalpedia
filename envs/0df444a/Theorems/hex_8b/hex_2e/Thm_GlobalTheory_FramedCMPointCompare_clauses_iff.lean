-- Prove2me | Theorems.hex_8b.hex_2e.Thm_GlobalTheory_FramedCMPointCompare_clauses_iff
-- name    : GlobalTheory.FramedCMPointCompare.clauses_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:07:17.64605+00:00
-- url     : https://prove2.me/theorems/8b2ec0fa-d60f-50e7-9b20-8b28dec5001d
-- title:
--   Framed CMPoint Compare: clauses iff
-- statement:
--   The Framed CMPoint Compare construction uses the clauses iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L208-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L208-L235

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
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

theorem GlobalTheory.FramedCMPointCompare.clauses_iff (T : Core D) (j : ℕ) (La : ℝ) (k : (T.U j T.σ₀).Comp) (x₀ : ((T.U j T.σ₀).X k).dom) :
    letI := T.Q.H.starRing
    ∀ (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q) (L : LamLetters o) (σ₁ : o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀)
      (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (eY : o.xB.P.A ≅ Over.mk (gxSnd y.x)),
      LamPtClauses T j La k x₀ o L σ₁ y eY ↔
        IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o (lettersEquiv o L) (embEquiv T.σ₀ o.K₁ σ₁).1 y
          (eY.hom.left ≫ gxFst y.x) := by sorry
