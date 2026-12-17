-- Prove2me | Theorems.hex_cc.hex_4d.Thm_KeychainProblem_padded_matrix_encoder
-- name    : KeychainProblem.padded_matrix_encoder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:17:26.099601+00:00
-- url     : https://prove2.me/theorems/cc4d0607-8785-5657-8fc1-34f00632f7ea
-- title:
--   Polynomial-time encoding of the padded matrix as a uniform KOS instance
-- statement:
--   There exists a polynomial-time transformation on bit strings which takes the code of an $n$-by-$n$ Boolean matrix $M$ to the code of a keychain order selection instance with $n+1$ keys, $n+1$ keychains and uniform prior. Its incidence matrix $A$ has an all-ones first row and last column. Using zero-based indices, its other entries satisfy
--   $$
--   A_{r+1,l}=1-M_{l,r}.
--   $$
--   On malformed strings the transformation returns the empty string. This is the instance construction in the reduction from downward-facing bipartite permutation.
-- source:
--   Deo-Campo Vuong et al., The Keychain Problem, https://arxiv.org/abs/2509.06187v2, Appendix F.1.3, p. 43, first two paragraphs of the proof of Theorem 3. The bit representation is that of the mission. The empty output extends the construction to malformed inputs.

import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection
open KeychainProblem

theorem KeychainProblem.padded_matrix_encoder :
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      (∀ (n : ℕ) (M : Fin n → Fin n → Bool),
        ∃ C : Fin (n+1) → Finset (Fin (n+1)),
          (∀ j, adjMatrix C 0 j = true) ∧
          (∀ i, adjMatrix C i (Fin.last n) = true) ∧
          (∀ l r : Fin n, adjMatrix C r.succ l.castSucc = !M l r) ∧
          f (sqMatCode M).enc =
            (KOSInstQ.mk (n+1) (n+1) C (fun _ => 1 / ((n+1 : ℕ) : ℚ))).code.enc) ∧
      ∀ x, (¬ ∃ (n : ℕ) (M : Fin n → Fin n → Bool), x = (sqMatCode M).enc) → f x = [] := by sorry
