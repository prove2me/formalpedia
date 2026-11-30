-- Prove2me | Theorems.hex_c3.hex_a0.Thm_DeciSigma1_Semantics_SignSelection_leastShape_flip_f
-- name    : DeciSigma1.Semantics.SignSelection.leastShape_flip_f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:29:22.25973+00:00
-- url     : https://prove2.me/theorems/c3a0ce85-8d89-40f7-8ac3-d580afc2f87a
-- title:
--   Sign Selection: least Shape flip f
-- statement:
--   Constructor positions of the least shape agree at `u^p` and `u^{1-p}`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Semantics/Selector.lean#L148-L154
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Semantics/Selector.lean#L148-L154

module
public import Definitions.hex_ef.hex_57.Def_LeanPool_DeciSigma1_Constraints_Signed
public import Definitions.hex_18.hex_89.Def_LeanPool_DeciSigma1_Satisfiability_Shape
public import Definitions.hex_29.hex_06.Def_LeanPool_DeciSigma1_Semantics_Selector
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics DeciSigma1.Semantics.SignSelection
open DeciSigma1.Constraints DeciSigma1.Constraints.Covariant DeciSigma1.Constraints.Signed
open DeciSigma1.Satisfiability
variable {n : ℕ} {V : Type*}
variable {ψ : List (LitT n (V × Bool))}

theorem DeciSigma1.Semantics.SignSelection.leastShape_flip_f (hc : FlipClosed ψ) (z : (V × Bool)) (π : List (Fin n)) :
    (leastShape ψ z).fn π = some .f ↔ (leastShape ψ (flipV z)).fn π = some .f := by sorry
