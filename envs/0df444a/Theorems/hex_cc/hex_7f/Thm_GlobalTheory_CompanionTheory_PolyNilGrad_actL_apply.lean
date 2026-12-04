-- Prove2me | Theorems.hex_cc.hex_7f.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_actL_apply
-- name    : GlobalTheory.CompanionTheory.PolyNilGrad.actL_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:36.082278+00:00
-- url     : https://prove2.me/theorems/cc7f6f31-7c0c-5b38-b9ff-939afdb10b32
-- title:
--   Poly Nil Grad: act L apply
-- statement:
--   The Poly Nil Grad construction uses the act L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PolynomialNilpotentPath.lean#L210-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/PolynomialNilpotentPath.lean#L210-L211

import Mathlib
import Definitions.hex_36.hex_5f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_AbsoluteL2Bound
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_06.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_AffineGL_GenSpace
import Definitions.hex_66.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreserved
import Definitions.hex_ef.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansion
import Definitions.hex_a0.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetBasis
import Definitions.hex_dc.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ConjQdet
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_15.hex_06.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_coeff
import Theorems.hex_03.hex_27.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_eval
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_monic
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CompanionTheory_Dblock_CentreManyBlocks_isIntegral_coeff_of_shifted_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolyNilGrad
open Formalism.REAL (GlRel qdet)
open GlobalTheory.SmGL (stdBlocks modExp blk)
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks (sumPoly sumPoly_monic sumPoly_coeff sumPoly_eval)
open GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks (isIntegral_coeff_of_shifted_prod)
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec.J
local notation "aM" => ReciprocityTheory.ChartRestriction.DS.actM
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem GlobalTheory.CompanionTheory.PolyNilGrad.actL_apply (E : Fin n → Fin n → Module.End ℂ V) (P : Matrix (Fin n) (Fin n) ℂ) :
    actL E P = aM E P := by sorry
