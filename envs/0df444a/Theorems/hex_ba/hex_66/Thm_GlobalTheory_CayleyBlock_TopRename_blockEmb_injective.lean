-- Prove2me | Theorems.hex_ba.hex_66.Thm_GlobalTheory_CayleyBlock_TopRename_blockEmb_injective
-- name    : GlobalTheory.CayleyBlock.TopRename.blockEmb_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:52:34.736951+00:00
-- url     : https://prove2.me/theorems/ba66970f-4947-5dfd-9381-ef7c936890b4
-- title:
--   Top Rename: block Emb injective
-- statement:
--   The Top Rename construction uses the block Emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L25-L30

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

theorem GlobalTheory.CayleyBlock.TopRename.blockEmb_injective : Function.Injective (blockEmb hc) := by sorry
