-- Prove2me | Theorems.hex_82.hex_23.Thm_P2M_GlobalTheory_CayleyBlock_TopRename_permOf_apply__26053556f140
-- name    : P2M_GlobalTheory_CayleyBlock_TopRename_permOf_apply__26053556f140
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:57.807483+00:00
-- url     : https://prove2.me/theorems/8223de74-2662-5971-84a2-92f49933d35d
-- title:
--   P2 M Global Theory Cayley Block Top Rename perm Of apply  26053556f140: P2 M Global Theory Cayley Block Top Rename perm Of apply  26053556f140
-- statement:
--   The P2 M Global Theory Cayley Block Top Rename perm Of apply  26053556f140 construction uses the P2 M Global Theory Cayley Block Top Rename perm Of apply  26053556f140 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean#L35-L37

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

theorem P2M_GlobalTheory_CayleyBlock_TopRename_permOf_apply__26053556f140 (τ : Fin q → Equiv.Perm (Fin p)) (j : Fin p) (b : Fin q) :
    permOf hc τ (idx hc (j, b)) = idx hc ((τ b)⁻¹ j, b) := by sorry

alias «GlobalTheory».«CayleyBlock».«TopRename».«permOf_apply'» := P2M_GlobalTheory_CayleyBlock_TopRename_permOf_apply__26053556f140
