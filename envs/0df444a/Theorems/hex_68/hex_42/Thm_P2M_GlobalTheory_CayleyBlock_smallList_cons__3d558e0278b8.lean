-- Prove2me | Theorems.hex_68.hex_42.Thm_P2M_GlobalTheory_CayleyBlock_smallList_cons__3d558e0278b8
-- name    : P2M_GlobalTheory_CayleyBlock_smallList_cons__3d558e0278b8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:11:03.182547+00:00
-- url     : https://prove2.me/theorems/68420450-20d1-5894-be5f-da36f1ed8f0a
-- title:
--   P2 M Global Theory Cayley Block small List cons  3d558e0278b8: P2 M Global Theory Cayley Block small List cons  3d558e0278b8
-- statement:
--   The P2 M Global Theory Cayley Block small List cons  3d558e0278b8 construction uses the P2 M Global Theory Cayley Block small List cons  3d558e0278b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L16-L19

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyOperatorPowEqSignedSumPartialDerivs
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
set_option autoImplicit false
open GlobalTheory GlobalTheory.CayleyBlock

theorem P2M_GlobalTheory_CayleyBlock_smallList_cons__3d558e0278b8 {p q : ℕ} (σ : Equiv.Perm (Fin p)) (τ : Fin q → Equiv.Perm (Fin p)) :
    smallList (Fin.cons σ τ : Fin (q + 1) → Equiv.Perm (Fin p)) =
      (List.finRange p).map (fun j => (σ j, j)) ++ smallList τ := by sorry

alias «GlobalTheory».«CayleyBlock».«smallList_cons'» := P2M_GlobalTheory_CayleyBlock_smallList_cons__3d558e0278b8
