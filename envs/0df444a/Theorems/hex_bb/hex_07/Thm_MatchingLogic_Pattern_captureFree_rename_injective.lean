-- Prove2me | Theorems.hex_bb.hex_07.Thm_MatchingLogic_Pattern_captureFree_rename_injective
-- name    : MatchingLogic.Pattern.captureFree_rename_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:17:57.937881+00:00
-- url     : https://prove2.me/theorems/bb0735e8-6c11-4669-929d-7149876677d0
-- title:
--   Pattern: capture Free rename injective
-- statement:
--   Capture-freedom is preserved by an injective renaming.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Renaming.lean#L121-L140
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/MatchingLogic/EntryIII/Renaming.lean#L121-L140

module
public import Definitions.hex_17.hex_93.Def_LeanPool_MatchingLogic_ProofSystem
public import Mathlib.Logic.Denumerable
public import Definitions.hex_b0.hex_62.Def_LeanPool_MatchingLogic_EntryIII_Renaming
set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature} {Var Var' Var'' : Type}
open MatchingLogic.Pattern

theorem MatchingLogic.Pattern.captureFree_rename_injective
    (f : Var → Var') (hf : Function.Injective f) {x y : Var} {p : Pattern S Var}
    (h : CaptureFree x y p) :
    CaptureFree (f x) (f y) (p.rename f) := by sorry
