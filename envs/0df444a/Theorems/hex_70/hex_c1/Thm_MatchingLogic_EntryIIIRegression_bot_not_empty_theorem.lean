-- Prove2me | Theorems.hex_70.hex_c1.Thm_MatchingLogic_EntryIIIRegression_bot_not_empty_theorem
-- name    : MatchingLogic.EntryIIIRegression.bot_not_empty_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:40:50.400809+00:00
-- url     : https://prove2.me/theorems/70c17823-bf58-43bd-9929-e8dd4515df9f
-- title:
--   Entry IIIRegression: bot not empty theorem
-- statement:
--   Soundness transfers the explicit bottom countermodel to non-provability.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L94-L97
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Regression.lean#L94-L97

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

theorem MatchingLogic.EntryIIIRegression.bot_not_empty_theorem :
    ¬ Provable (∅ : Set (Pattern AuditSig Nat)) .bot := by sorry
