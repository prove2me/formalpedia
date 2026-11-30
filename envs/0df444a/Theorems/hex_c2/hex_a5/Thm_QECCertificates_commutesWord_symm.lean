-- Prove2me | Theorems.hex_c2.hex_a5.Thm_QECCertificates_commutesWord_symm
-- name    : QECCertificates.commutesWord_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:14:08.758674+00:00
-- url     : https://prove2.me/theorems/c2a5df14-c564-4f24-9c19-4c5806cefb7b
-- title:
--   QECCertificates: commutes Word symm
-- statement:
--   The QECCertificates construction uses the commutes Word symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/QECCertificates/Pauli/Expr.lean#L159-L163
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/QECCertificates/Pauli/Expr.lean#L159-L163

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_da.hex_30.Def_LeanPool_QECCertificates_Pauli_Expr
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}

theorem QECCertificates.commutesWord_symm {u v : PauliWord n} (h : commutesWord u v) : commutesWord v u := by sorry
