-- Prove2me | Theorems.hex_82.hex_39.Thm_DeciSigma1_Full_Reduction_realize_observations
-- name    : DeciSigma1.Full.Reduction.realize_observations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:21:03.458118+00:00
-- url     : https://prove2.me/theorems/8239235b-f965-41f7-aa85-3cc65501c5a4
-- title:
--   Reduction: realize observations
-- statement:
--   The Reduction construction uses the realize observations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Full/Reduction/Transfer.lean#L39-L47
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Full/Reduction/Transfer.lean#L39-L47

module
public import Definitions.hex_25.hex_0d.Def_LeanPool_DeciSigma1_Full_Reduction_Realization
public import Definitions.hex_68.hex_df.Def_LeanPool_DeciSigma1_Full_Basic
public import Definitions.hex_78.hex_b3.Def_LeanPool_DeciSigma1_Full_Models_Signed_Transfer
public import Definitions.hex_d0.hex_52.Def_LeanPool_DeciSigma1_Full_Reduction_Transfer
public import Theorems.hex_e2.hex_4d.Thm_DeciSigma1_Full_Models_PrefixPair_realize_observations

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Full DeciSigma1.Full.Reduction
open DeciSigma1.Semantics
open DeciSigma1.Full.Models DeciSigma1.Constraints
variable {n k : Nat} {V : Type}
variable {c : Fin n → Bool} {Γ : List (LitT n V)} {q : Fin k → V × V}

theorem DeciSigma1.Full.Reduction.realize_observations {C : Semantics.Tree n → Prop} (h : Signed.BoundRealization C c Γ)
    (O : List (Signed.Observation n V))
    (hs : ∃ ρ, SatT c ρ Γ ∧ ∀ o ∈ O, o.Holds c ρ) :
    ∃ τ, (∀ v, C (τ v)) ∧ SatT c τ Γ ∧ ∀ o ∈ O, o.Holds c τ := by sorry
