-- Prove2me | Theorems.hex_87.hex_cf.Thm_GlobalTheory_BigRec_phRec_of_firstMin
-- name    : GlobalTheory.BigRec.phRec_of_firstMin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:15:56.645321+00:00
-- url     : https://prove2.me/theorems/87cfde4c-caae-5fd0-8227-4608b2a7efdb
-- title:
--   Big Rec: ph Rec of first Min
-- statement:
--   The Big Rec construction uses the ph Rec of first Min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExpLeOfNegLogSqrtLe.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExpLeOfNegLogSqrtLe.lean#L110-L115

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_ae.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExpLeOfNegLogSqrtLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.BigRec.phRec_of_firstMin : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (σ : T.Q.c.F →+* ℂ) (wL : WeightFamilies.Wt D j) (N N' i : ℕ) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (e : Fin (N' + 1) ≃ Fin N) (et : (recB h.toLawsCore).Cusp j (etWt D j i)) (th tableLineDegreeFive DF tableLineDegreeTwo c : ℝ), GoodEmb T.Q.c σ → 0 < th → I2AtFramePoints (T.U j) (xiR D) (fun m => (w (e m)).1) (wtA wL, wL.n) th tableLineDegreeFive DF c → NoCommonZero (T.Q.Xo j) T.Q.c (fun m => (w m).1) → (∀ k : (T.U j σ).Comp, ∀ x ∈ ((T.U j σ).X k).dom, ((T.U j σ).X k).pnorm (laU (T.U j σ) (wtA (etWt D j i)) ((etWt D j i)).n k) (rdU (T.U j σ) et.1 k) x ≤ Real.exp (-(i : ℝ) * (ReciprocityTheory.ChartRestriction.G.I2.phiFD ((T.U j σ).X k) th x - tableLineDegreeTwo))) → PhRec h j σ w i et c := by sorry
