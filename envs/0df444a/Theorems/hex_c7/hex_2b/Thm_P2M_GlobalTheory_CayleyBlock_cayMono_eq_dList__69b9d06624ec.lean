-- Prove2me | Theorems.hex_c7.hex_2b.Thm_P2M_GlobalTheory_CayleyBlock_cayMono_eq_dList__69b9d06624ec
-- name    : P2M_GlobalTheory_CayleyBlock_cayMono_eq_dList__69b9d06624ec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:13:23.035564+00:00
-- url     : https://prove2.me/theorems/c72b4013-bd8c-5d70-a4eb-58f53f7d6d9d
-- title:
--   P2 M Global Theory Cayley Block cay Mono eq d List  69b9d06624ec: P2 M Global Theory Cayley Block cay Mono eq d List  69b9d06624ec
-- statement:
--   The P2 M Global Theory Cayley Block cay Mono eq d List  69b9d06624ec construction uses the P2 M Global Theory Cayley Block cay Mono eq d List  69b9d06624ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L26-L29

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

theorem P2M_GlobalTheory_CayleyBlock_cayMono_eq_dList__69b9d06624ec {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    cayMono p ℂ σ = dList ((List.finRange p).map fun j => (σ j, j)) := by sorry

alias «GlobalTheory».«CayleyBlock».«cayMono_eq_dList'» := P2M_GlobalTheory_CayleyBlock_cayMono_eq_dList__69b9d06624ec
