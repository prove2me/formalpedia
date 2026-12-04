-- Prove2me | Theorems.hex_ae.hex_50.Thm_GlobalTheory_FibreProj_DetPol_det_add_perturb_eq
-- name    : GlobalTheory.FibreProj.DetPol.det_add_perturb_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:16:35.987991+00:00
-- url     : https://prove2.me/theorems/ae509bc4-b5d9-5438-bd79-18a25c6d1723
-- title:
--   Det Pol: det add perturb eq
-- statement:
--   The Det Pol construction uses the det add perturb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDetHermitianSumZero.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDetHermitianSumZero.lean#L143-L150

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDetHermitianSumZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
open GlobalTheory GlobalTheory.FibreProj GlobalTheory.FibreProj.DetPol

theorem GlobalTheory.FibreProj.DetPol.det_add_perturb_eq {D d : ℕ} {β : Type} [Fintype β] (A : Matrix (Fin D) (Fin D) ℂ)
    (P : Matrix (Fin D) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin D) ℂ) (K : β → Matrix (Fin d) (Fin d) ℂ)
    (c : β → ℂ) :
    Matrix.det (A + ∑ b, c b • (P * K b * Q)) =
      Matrix.det (Matrix.fromBlocks A (-(P * ∑ b, c b • K b)) Q 1) := by sorry
