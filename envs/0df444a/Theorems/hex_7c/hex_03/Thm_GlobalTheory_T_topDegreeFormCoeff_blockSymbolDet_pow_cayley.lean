-- Prove2me | Theorems.hex_7c.hex_03.Thm_GlobalTheory_T_topDegreeFormCoeff_blockSymbolDet_pow_cayley
-- name    : GlobalTheory.T.topDegreeFormCoeff_blockSymbolDet_pow_cayley
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:09:35.257795+00:00
-- url     : https://prove2.me/theorems/7c038c6d-df9c-5e9c-84b5-c6b7772df2fb
-- title:
--   T: top Degree Form Coeff block Symbol Det pow cayley
-- statement:
--   The T construction uses the top Degree Form Coeff block Symbol Det pow cayley property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayleyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffBlockSymbolDetPowCayleyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffBlockSymbolDetPowCayley
import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_80.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffBlockSymbolDetPowCayleyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.topDegreeFormCoeff_blockSymbolDet_pow_cayley : ∀ (p q : ℕ) (h1 : Fintype.card (Unit × Fin p × Fin q) = p * q), GlobalTheory.GoodMetric.topCoeff ((GlobalTheory.DomainDens.blockSym h1 ()).det ^ q) = ∏ i ∈ Finset.range p, (((q + i).factorial : ℂ) / i.factorial) := by sorry
