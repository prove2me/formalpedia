-- Prove2me | Theorems.hex_6c.hex_c8.Thm_MatchingLogic_EntryIIIRegression_reflexive_local_antecedent
-- name    : MatchingLogic.EntryIIIRegression.reflexive_local_antecedent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:41:45.160799+00:00
-- url     : https://prove2.me/theorems/6cc8e948-5e3d-44fa-98c5-e859bf75b985
-- title:
--   Entry IIIRegression: reflexive local antecedent
-- statement:
--   The semantic antecedent used below is inhabited by reflexivity.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L207-L212
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L207-L212

module
public import Definitions.hex_64.hex_31.Def_LeanPool_MatchingLogic_EntryIII_Completion
public import Definitions.hex_62.hex_e7.Def_LeanPool_MatchingLogic_EntryIII_Countertheory
public import Mathlib.Logic.Equiv.List
public import Definitions.hex_95.hex_f4.Def_LeanPool_MatchingLogic_EntryIII_CanonicalConstruction
public import Definitions.hex_b1.hex_ab.Def_LeanPool_MatchingLogic_EntryIII_Conclusion
public import Definitions.hex_6c.hex_d6.Def_LeanPool_MatchingLogic_EntryIII_SignatureRestriction
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.Nat
public import Definitions.hex_f4.hex_ca.Def_LeanPool_MatchingLogic_EntryIII_Regression
set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic MatchingLogic.EntryIIIRegression
open Set

theorem MatchingLogic.EntryIIIRegression.reflexive_local_antecedent :
    LocalCons ({(.var 0 : Pattern AuditSig Nat)} : Set (Pattern AuditSig Nat))
      (.var 0) := by sorry
