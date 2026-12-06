-- Prove2me | Theorems.hex_d8.hex_5c.Thm_GlobalTheory_CayleyBlock_bigList_nodup
-- name    : GlobalTheory.CayleyBlock.bigList_nodup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:18:51.134185+00:00
-- url     : https://prove2.me/theorems/d85c19eb-e62e-53c1-b4b1-ece84e9d9f15
-- title:
--   Cayley Block: big List nodup
-- statement:
--   The Cayley Block construction uses the big List nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayley.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayley.lean#L26-L36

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
open GlobalTheory GlobalTheory.CayleyBlock

theorem GlobalTheory.CayleyBlock.bigList_nodup {p q : ℕ} (τ : Fin q → Equiv.Perm (Fin p)) : (bigList τ).Nodup := by sorry
