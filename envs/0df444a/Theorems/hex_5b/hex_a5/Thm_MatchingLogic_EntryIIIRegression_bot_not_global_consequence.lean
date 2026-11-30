-- Prove2me | Theorems.hex_5b.hex_a5.Thm_MatchingLogic_EntryIIIRegression_bot_not_global_consequence
-- name    : MatchingLogic.EntryIIIRegression.bot_not_global_consequence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:40:42.696273+00:00
-- url     : https://prove2.me/theorems/5ba55023-5b86-44e6-826c-66019f99ed60
-- title:
--   Entry IIIRegression: bot not global consequence
-- statement:
--   Bottom is not even a semantic consequence of the empty theory.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L74-L81
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L74-L81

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

theorem MatchingLogic.EntryIIIRegression.bot_not_global_consequence :
    ¬ GlobalCons (∅ : Set (Pattern AuditSig Nat))
      (.bot : Pattern AuditSig Nat) := by sorry
