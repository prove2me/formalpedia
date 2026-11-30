-- Prove2me | Theorems.hex_a7.hex_cf.Thm_DeciSigma1_Constraints_Ranked_Extension_middle_original
-- name    : DeciSigma1.Constraints.Ranked.Extension.middle_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:57:32.24283+00:00
-- url     : https://prove2.me/theorems/a7cf6871-bea5-4152-928b-a56be375efa5
-- title:
--   Extension: middle original
-- statement:
--   A variable derivably between two original variables is itself original.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Constraints/RankedExtensions.lean#L139-L148
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Constraints/RankedExtensions.lean#L139-L148

module
public import Definitions.hex_36.hex_37.Def_LeanPool_DeciSigma1_Satisfiability_Decide
public import Definitions.hex_f3.hex_23.Def_LeanPool_DeciSigma1_Constraints_RankedExtensions
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Constraints
open DeciSigma1.Constraints.Ranked
variable {n k m : ℕ}
variable {Γ : List (LitT n (Fin k))} {ψ : List (LitT n (Fin (k + m)))}
  {Source Sink : Fin (k + m) → Prop} {rank : Fin (k + m) → ℕ}

theorem DeciSigma1.Constraints.Ranked.Extension.middle_original (e : Extension Γ ψ Source Sink rank)
    {u v : Fin k} {w : Fin (k + m)}
    (hl : Derives ψ (Fin.castAdd m u) w)
    (hr : Derives ψ w (Fin.castAdd m v)) : ∃ t : Fin k, w = Fin.castAdd m t := by sorry
