-- Prove2me | Theorems.hex_c9.hex_53.Thm_MohP3_Summary_Q_le_P
-- name    : MohP3.Summary.Q_le_P
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T22:42:09.759332+00:00
-- url     : https://prove2.me/theorems/c953b4d7-0b78-5a5d-bded-7263abc0f196
-- title:
--   Summary: Q le P
-- statement:
--   The two reverse identities imply this inclusion.
--
--   Source: https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3.lean#L97-L97
-- source:
--   https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3.lean#L97-L97

module
public import Definitions.hex_a6.hex_db.Def_MohP3_Defs
public import Definitions.hex_48.hex_77.Def_MohP3_Certificate
public import Definitions.hex_d7.hex_b3.Def_MohP3_Independence
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
public import Definitions.hex_e5.hex_3a.Def_MohP3_Kernel
public import Definitions.hex_3f.hex_86.Def_MohP3_Global
public import Definitions.hex_5e.hex_b1.Def_MohP3_FormalLocal
public import Definitions.hex_46.hex_32.Def_MohP3_Order
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure
public import Definitions.hex_a7.hex_35.Def_MohP3_Generation
public import Definitions.hex_af.hex_42.Def_MohP3_IndependenceK
public import Definitions.hex_08.hex_01.Def_MohP3_GlobalK
public import Definitions.hex_a8.hex_f0.Def_MohP3_Ara
public import Definitions.hex_e7.hex_9f.Def_MohP3_Height
public import Definitions.hex_d7.hex_a9.Def_MohP3_MvPowerSeriesAux
public import Definitions.hex_da.hex_92.Def_MohP3_HeightLocal
public import Definitions.hex_8c.hex_1e.Def_MohP3_HeightK
public import Definitions.hex_0f.hex_db.Def_MohP3_HilbertBurch
public import Definitions.hex_b3.hex_cd.Def_MohP3
public import Theorems.hex_a8.hex_b7.Thm_MohP3_Gen_Q_le_P
public import Theorems.hex_9c.hex_99.Thm_MohP3_Q_le_P

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3 MohP3.Summary

theorem MohP3.Summary.Q_le_P : Q ≤ P := by sorry
