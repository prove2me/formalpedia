-- Prove2me | Theorems.hex_ae.hex_27.Thm_GlobalTheory_CayleyBlock_bigList_sum
-- name    : GlobalTheory.CayleyBlock.bigList_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:19:27.3756+00:00
-- url     : https://prove2.me/theorems/ae272965-7a0e-5518-97f8-cda294997c0f
-- title:
--   Cayley Block: big List sum
-- statement:
--   The Cayley Block construction uses the big List sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayley.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayley.lean#L38-L41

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
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum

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
open GlobalTheory GlobalTheory.CayleyBlock

theorem GlobalTheory.CayleyBlock.bigList_sum {p q : ℕ} (τ : Fin q → Equiv.Perm (Fin p)) :
    ((bigList τ).map fun v => Finsupp.single v 1).sum = blockGraph τ := by sorry
