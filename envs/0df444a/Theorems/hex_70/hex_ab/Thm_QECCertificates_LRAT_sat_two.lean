-- Prove2me | Theorems.hex_70.hex_ab.Thm_QECCertificates_LRAT_sat_two
-- name    : QECCertificates.LRAT.sat_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T11:50:49.525965+00:00
-- url     : https://prove2.me/theorems/70ab95e1-5c67-4932-ac9d-6112c2b603a1
-- title:
--   LRAT: sat two
-- statement:
--   The semantics of a two-literal clause.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/QECCertificates/Reflect/Encode.lean#L84-L90
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/QECCertificates/Reflect/Encode.lean#L84-L90

module
public import Definitions.hex_5a.hex_77.Def_LeanPool_QECCertificates_Reflect_LRAT
public import Definitions.hex_1f.hex_1b.Def_LeanPool_QECCertificates_Reflect_Encode
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates QECCertificates.LRAT

theorem QECCertificates.LRAT.sat_two {σ : Assign} {a b : Lit} (h : SatClause σ [a, b]) :
    σ a.1 = a.2 ∨ σ b.1 = b.2 := by sorry
