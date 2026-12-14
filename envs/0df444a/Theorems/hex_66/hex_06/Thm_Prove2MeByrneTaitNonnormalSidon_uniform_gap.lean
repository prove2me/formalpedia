-- Prove2me | Theorems.hex_66.hex_06.Thm_Prove2MeByrneTaitNonnormalSidon_uniform_gap
-- name    : Prove2MeByrneTaitNonnormalSidon.uniform_gap
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:35:52.389253+00:00
-- url     : https://prove2.me/theorems/66067a49-42ca-5f1a-81b6-0bc35326b6e7
-- title:
--   The explicit large-group threshold and density gap
-- statement:
--   If additionally |Γ|≥2(2h)^k, every ordered k-fold Sidon set satisfies |A|≤(1+[2(h−1)]^(−k))^(−1/k)|Γ|^(1/k). [Original source](https://arxiv.org/abs/2509.07750) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/byrne-tait-odd-sidon/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/byrne-tait-odd-sidon/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/ByrneTaitOddSidon.lean)
-- source:
--   Byrne and Tait, concluding Question (2) in arXiv v1 and Question (1) in the journal, https://arxiv.org/abs/2509.07750

import Definitions.hex_ef.hex_bb.Def_Prove2MeByrneTaitNonnormalSidon

open Prove2MeByrneTaitNonnormalSidon

open scoped BigOperators

theorem Prove2MeByrneTaitNonnormalSidon.uniform_gap {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ)
    (hAbl : ∀ a b : H, a*b=b*a) (k : ℕ) (hk : 2 ≤ k) (A : Finset Γ)
    (hh : 2 ≤ H.index) (hΓ : 2*(2*H.index)^k ≤ Fintype.card Γ) (hS : Sidon A k) :
    let h := (H.index : ℝ)
    (A.card : ℝ) ≤ (1+((2*(h-1))^k)⁻¹)^(-(1 : ℝ)/k)*
      (Fintype.card Γ : ℝ)^((1 : ℝ)/k) := by sorry
