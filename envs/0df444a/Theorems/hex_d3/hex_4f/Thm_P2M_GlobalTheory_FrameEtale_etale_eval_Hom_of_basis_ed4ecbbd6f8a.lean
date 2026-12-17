-- Prove2me | Theorems.hex_d3.hex_4f.Thm_P2M_GlobalTheory_FrameEtale_etale_eval_Hom_of_basis_ed4ecbbd6f8a
-- name    : P2M_GlobalTheory_FrameEtale_etale_eval_Hom_of_basis_ed4ecbbd6f8a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:20:33.074342+00:00
-- url     : https://prove2.me/theorems/d34fd71e-b6db-58ad-a283-04b1d2595c7e
-- title:
--   P2 M Global Theory Frame Etale etale eval Hom of basis ed4ecbbd6f8a: P2 M Global Theory Frame Etale etale eval Hom of basis ed4ecbbd6f8a
-- statement:
--   The P2 M Global Theory Frame Etale etale eval Hom of basis ed4ecbbd6f8a construction uses the P2 M Global Theory Frame Etale etale eval Hom of basis ed4ecbbd6f8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCoordinatesOnOpenOfIsTopFormFrame.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCoordinatesOnOpenOfIsTopFormFrame.lean#L19-L29

import Mathlib
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_88.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKaehlerBasisDifferentialsOfTopFormFrame
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_3f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCoordinatesOnOpenOfIsTopFormFrame
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.LogPair
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameEtale

theorem P2M_GlobalTheory_FrameEtale_etale_eval_Hom_of_basis_ed4ecbbd6f8a {k A : Type} [CommRing k] [CommRing A] (α : k →+* A) (hα : α.Smooth)
    {n : ℕ} (z : Fin n → A) (b : Module.Basis (Fin n) A (Omega α)) (hb : ∀ i, b i = dFun α (z i)) :
    (MvPolynomial.eval₂Hom α z).Etale := by sorry

alias «GlobalTheory».«FrameEtale».«etale_eval₂Hom_of_basis» := P2M_GlobalTheory_FrameEtale_etale_eval_Hom_of_basis_ed4ecbbd6f8a
