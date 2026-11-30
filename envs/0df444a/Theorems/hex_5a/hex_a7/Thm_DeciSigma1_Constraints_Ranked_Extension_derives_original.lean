-- Prove2me | Theorems.hex_5a.hex_a7.Thm_DeciSigma1_Constraints_Ranked_Extension_derives_original
-- name    : DeciSigma1.Constraints.Ranked.Extension.derives_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:54:28.528544+00:00
-- url     : https://prove2.me/theorems/5aa711e4-bfad-4f77-adaa-520cadf60951
-- title:
--   Extension: derives original
-- statement:
--   The derivations between original variables are those of the original constraint.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Constraints/RankedExtensions.lean#L181-L183
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Constraints/RankedExtensions.lean#L181-L183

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

theorem DeciSigma1.Constraints.Ranked.Extension.derives_original (e : Extension Γ ψ Source Sink rank) (u v : Fin k) :
    Derives ψ (Fin.castAdd m u) (Fin.castAdd m v) ↔ Derives Γ u v := by sorry
