-- Prove2me | Theorems.hex_8a.hex_78.Thm_GlobalTheory_topCoeff_blockSym_det_pow
-- name    : GlobalTheory.topCoeff_blockSym_det_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:52.467477+00:00
-- url     : https://prove2.me/theorems/8a781b29-43ad-57d4-b425-187190ccd447
-- title:
--   Global Theory: top Coeff block Sym det pow
-- statement:
--   The Global Theory construction uses the top Coeff block Sym det pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayley.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayley.lean#L77-L88

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_82.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddiStatement
import Definitions.hex_34.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyOperatorPowEqSignedSumPartialDerivsStatement
import Definitions.hex_92.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstantCoeffCayleyOperatorPowDeterminantPowStatement
import Definitions.hex_8d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffComposedPartialDerivListOfNodupStatement
import Definitions.hex_3e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffBlockSymbolDetPowCayley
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
open MvPolynomial ReciprocityTheory.PGsh
open GlobalTheory.CayleyBlock ReciprocityTheory.PGsh MvPolynomial

theorem GlobalTheory.topCoeff_blockSym_det_pow : ∀ (p q : ℕ) (h1 : Fintype.card (Unit × Fin p × Fin q) = p * q),
    GlobalTheory.GoodMetric.topCoeff ((GlobalTheory.DomainDens.blockSym h1 ()).det ^ q) =
      ∏ i ∈ Finset.range p, (((q + i).factorial : ℂ) / i.factorial) := by sorry
