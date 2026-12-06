-- Prove2me | Theorems.hex_55.hex_3a.Thm_P2M_GlobalTheory_CayleyBlock_sgnProd_cons__0a60edb8675c
-- name    : P2M_GlobalTheory_CayleyBlock_sgnProd_cons__0a60edb8675c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:13:33.355356+00:00
-- url     : https://prove2.me/theorems/553ad183-9cd7-5665-b082-182c8a7ca0b1
-- title:
--   P2 M Global Theory Cayley Block sgn Prod cons  0a60edb8675c: P2 M Global Theory Cayley Block sgn Prod cons  0a60edb8675c
-- statement:
--   The P2 M Global Theory Cayley Block sgn Prod cons  0a60edb8675c construction uses the P2 M Global Theory Cayley Block sgn Prod cons  0a60edb8675c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L21-L24

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyOperatorPowEqSignedSumPartialDerivs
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

theorem P2M_GlobalTheory_CayleyBlock_sgnProd_cons__0a60edb8675c {p q : ℕ} (σ : Equiv.Perm (Fin p)) (τ : Fin q → Equiv.Perm (Fin p)) :
    sgnProd (Fin.cons σ τ : Fin (q + 1) → Equiv.Perm (Fin p)) =
      (Equiv.Perm.sign σ : ℤ) * sgnProd τ := by sorry

alias «GlobalTheory».«CayleyBlock».«sgnProd_cons'» := P2M_GlobalTheory_CayleyBlock_sgnProd_cons__0a60edb8675c
