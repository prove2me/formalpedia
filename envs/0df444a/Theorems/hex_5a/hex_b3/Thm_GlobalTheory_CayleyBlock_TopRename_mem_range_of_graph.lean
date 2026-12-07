-- Prove2me | Theorems.hex_5a.hex_b3.Thm_GlobalTheory_CayleyBlock_TopRename_mem_range_of_graph
-- name    : GlobalTheory.CayleyBlock.TopRename.mem_range_of_graph
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:52:31.721035+00:00
-- url     : https://prove2.me/theorems/5ab3da8e-fe0b-5d07-b4bb-ccc93ddccc0e
-- title:
--   Top Rename: mem range of graph
-- statement:
--   The Top Rename construction uses the mem range of graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L72-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L72-L100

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

theorem GlobalTheory.CayleyBlock.TopRename.mem_range_of_graph (w : Equiv.Perm (Fin (p * q))) (u : Fin q × Fin p × Fin p →₀ ℕ)
    (h : u.mapDomain (blockEmb hc) = ∑ a, Finsupp.single (a, w a) 1) : ∃ τ, permOf hc τ = w := by sorry
