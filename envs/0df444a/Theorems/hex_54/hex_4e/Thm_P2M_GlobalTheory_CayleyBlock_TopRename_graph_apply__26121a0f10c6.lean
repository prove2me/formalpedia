-- Prove2me | Theorems.hex_54.hex_4e.Thm_P2M_GlobalTheory_CayleyBlock_TopRename_graph_apply__26121a0f10c6
-- name    : P2M_GlobalTheory_CayleyBlock_TopRename_graph_apply__26121a0f10c6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:13:08.641734+00:00
-- url     : https://prove2.me/theorems/544edeaa-6f8f-5d36-8001-a100aecd8a13
-- title:
--   P2 M Global Theory Cayley Block Top Rename graph apply  26121a0f10c6: P2 M Global Theory Cayley Block Top Rename graph apply  26121a0f10c6
-- statement:
--   The P2 M Global Theory Cayley Block Top Rename graph apply  26121a0f10c6 construction uses the P2 M Global Theory Cayley Block Top Rename graph apply  26121a0f10c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L58-L61

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi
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
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
open GlobalTheory GlobalTheory.CayleyBlock
open GlobalTheory.CayleyBlock.TopRename
variable {p q : ℕ} (hc : Fintype.card (Unit × Fin p × Fin q) = p * q)

theorem P2M_GlobalTheory_CayleyBlock_TopRename_graph_apply__26121a0f10c6 {n : ℕ} (g : Fin n → Fin n) (x y : Fin n) :
    (∑ a, Finsupp.single (a, g a) 1 : Fin n × Fin n →₀ ℕ) (x, y) = if g x = y then 1 else 0 := by sorry

alias «GlobalTheory».«CayleyBlock».«TopRename».«graph_apply'» := P2M_GlobalTheory_CayleyBlock_TopRename_graph_apply__26121a0f10c6
