-- Prove2me | Theorems.hex_94.hex_bf.Thm_GlobalTheory_ShFam_PerDet_horVal_frame
-- name    : GlobalTheory.ShFam.PerDet.horVal_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:29:15.584411+00:00
-- url     : https://prove2.me/theorems/94bfbcdf-eaed-56c5-91b1-32b4f4d5cd6b
-- title:
--   Per Det: hor Val frame
-- statement:
--   The Per Det construction uses the hor Val frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L25-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRelabelMatrix.lean#L25-L75

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrix
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PerDet

theorem GlobalTheory.ShFam.PerDet.horVal_frame {m n r : ℕ} (hr : m + n = r) (y : Matrix (Fin r) (Fin r) ℂ) (hy : y.det ≠ 0)
    (B : Matrix (Fin r) (Fin m ⊕ Fin n) ℂ) (B' : Matrix (Fin m ⊕ Fin n) (Fin r) ℂ) (hB : B * B' = 1)
    (t : ℂ) (ht : t ≠ 0) (K : Matrix (Fin m ⊕ Fin n) (Fin m) ℂ)
    (hK : ∀ a i, (B * K) a i = -t⁻¹ * y a (revIdx hr (Sum.inl i)))
    (C : Matrix (Fin n) (Fin m ⊕ Fin n) ℂ) (hC : ∀ i k, C i k = (y⁻¹ * B) (revIdx hr (Sum.inr i)) k) :
    horVal K C = (-t) ^ m * (B.submatrix (revIdx hr) id).det * y.det⁻¹ := by sorry
