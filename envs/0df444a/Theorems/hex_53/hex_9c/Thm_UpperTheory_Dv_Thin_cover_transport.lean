-- Prove2me | Theorems.hex_53.hex_9c.Thm_UpperTheory_Dv_Thin_cover_transport
-- name    : UpperTheory.Dv.Thin.cover_transport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:16:55.682905+00:00
-- url     : https://prove2.me/theorems/539c4441-4cc2-5517-806f-8e48327a6546
-- title:
--   Thin: cover transport
-- statement:
--   The Thin construction uses the cover transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCover.lean#L194-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ThinCover.lean#L194-L232

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_af.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMulStatement
import Definitions.hex_93.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonLevelCoverPullbackProbability
import Definitions.hex_9c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCuspFormPullbackGoodCover
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverPullbackMemBoundedCuspidalHolomorphic
import Definitions.hex_89.hex_71.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ThinCover
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC GlobalTheory.LevModel GlobalTheory.CovTop
noncomputable section
open UpperTheory UpperTheory.Dv UpperTheory.Dv.Thin
set_option maxHeartbeats 1600000

theorem UpperTheory.Dv.Thin.cover_transport (D : D7) (T : CoreJ D) (j : ℕ) (Y : Deep T.toCore j) (e : ℕ) (o : ℝ) (hT : LawsJ T)
    (hj : InR D j) (hG : Y.Good e o) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (ha : Dom a n)
    (σ : Y.d.c₂.F →+* ℂ) (hσ : GoodEmb Y.d.c₂ σ) :
    ∃ φ : (Σ k, Frame ((Y.U σ).X k).Ψ D.R.r) → Σ k, Frame ((T.U j (Y.resEmb σ)).X k).Ψ D.R.r,
      (∀ y : Σ k, Frame ((Y.U σ).X k).Ψ D.R.r, y.2 ∈ ((Y.U σ).X y.1).dom →
        (φ y).2 ∈ ((T.U j (Y.resEmb σ)).X (φ y).1).dom ∧
        ((T.U j (Y.resEmb σ)).X (φ y).1).firstMinimumSq (φ y).2 = ((Y.U σ).X y.1).firstMinimumSq y.2) ∧
      ∀ f ∈ cuspW (T.Q.Xo j) T.Q.c (T.U j) (wtZ a n), ∃ g ∈ cuspW Y.d.Xo₂ Y.d.c₂ Y.U (wtZ a n),
        ∀ y : Σ k, Frame ((Y.U σ).X k).Ψ D.R.r, y.2 ∈ ((Y.U σ).X y.1).dom →
          ptN (modelWt (Y.U σ) (wtZ a n)) (rdU (Y.U σ) g) y =
            ptN (modelWt (T.U j (Y.resEmb σ)) (wtZ a n)) (rdU (T.U j (Y.resEmb σ)) f) (φ y) ∧
          (rdU (Y.U σ) g y.1 y.2 ≠ 0 ↔ rdU (T.U j (Y.resEmb σ)) f (φ y).1 (φ y).2 ≠ 0) := by sorry
