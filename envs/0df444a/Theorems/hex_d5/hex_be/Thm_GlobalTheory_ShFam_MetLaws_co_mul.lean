-- Prove2me | Theorems.hex_d5.hex_be.Thm_GlobalTheory_ShFam_MetLaws_co_mul
-- name    : GlobalTheory.ShFam.MetLaws.co_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:59:56.111006+00:00
-- url     : https://prove2.me/theorems/d5be28b3-b1c3-5fad-b94f-b38ceed382ef
-- title:
--   Met Laws: co mul
-- statement:
--   The Met Laws construction uses the co mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricPullbackGramAndInvariance.lean#L28-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricPullbackGramAndInvariance.lean#L28-L61

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChangeStatement
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupActionStatement
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_84.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvariance
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetLaws
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.UG

theorem GlobalTheory.ShFam.MetLaws.co_mul {p q : ℕ} {g : GL (Fin p ⊕ Fin q) ℂ} (hg : g ∈ Upq p q)
    (F : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (hF : IsUnit F.toBlocks₂₂.det) (hz : moeb F 0 ∈ hcDom p q)
    (hw : moeb ((g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * F) 0 =
      moeb (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (moeb F 0)) :
    ((g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * F).toBlocks₁₁ -
        moeb ((g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * F) 0 *
          ((g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * F).toBlocks₂₁ =
        jW g (moeb F 0) * (F.toBlocks₁₁ - moeb F 0 * F.toBlocks₂₁) ∧
      ((g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * F).toBlocks₂₂ = kapQ g (moeb F 0) * F.toBlocks₂₂ := by sorry
