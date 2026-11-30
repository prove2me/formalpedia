-- Prove2me | Theorems.hex_c2.hex_ac.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_5_1_robust
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_5_1_robust
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:39.003958+00:00
-- url     : https://prove2.me/theorems/c2ac72cd-aa95-5e7a-bf5a-5680432b4c9a
-- title:
--   FGHS25 Lemma 4.5 / 5.1: robust truncated-linear circuit for the mesa construction
-- statement:
--   **Lemma 5.1 of FGHS25 in truncated-linear form (together with Lemma 5.2 this is Lemma 4.5): a robust linear circuit implementing the mesa construction.**
--
--   Let $n\ge1$, $N=2^n-1$, $\ell=1/N$ and $G=\{0,\ell,\dots,1\}^2$. Let $\Gamma\ge 12/\ell=12(2^n-1)$ and $\delta'>0$ be rationals, and let $B$ be a well-formed Boolean circuit with $w\ge 2n$ and $w\ge 5m$ input wires whose output, read as in `FGHS25Bool`, describes functions
--   $$a:G\to[0.45,0.55],\qquad g:G\to[-0.01,0.01]^2 .$$
--   Then in polynomial time one can compute a rational $\delta>0$ and a truncated-linear circuit $C$ (every gate is $x_k:=T_{[0,1]}(\alpha x_l+\beta x_r+\gamma)$ reading two earlier variables, variables $0,1$ being the inputs) such that $C$ implements the mesa construction described by $(\ell,\Gamma,a,g)$ **robustly**: for every perturbation $\pi$ with $|\pi_k|\le\delta$ for all gates $k$, there are heights $A_{p}=(A_p^c,A_p^r,A_p^t,A_p^l,A_p^b)$ with $|A_p^i-a(p)|\le\delta'$ for all $p\in G$ and all pieces $i$, such that for every $x\in[0,1]^2$
--   $$C^\pi(x)=\max_{p\in G} M\big(x;\,p,\,A_p,\,g(p)\big),$$
--   where $M$ is the mesa (minimum of the five affine pieces of FGHS25 §4.1) and $C^\pi$ is the circuit in which gate $k$ receives the additive perturbation $\pi_k$ inside its truncation.
--
--   "Polynomial time" means: there are polynomial-time computable maps $F_G,F_\delta$ on bit strings such that on input $\langle n,m,\Gamma,\delta',B\rangle$ (followed by arbitrary further bits) $F_G$ outputs the code of the gate list of $C$ and $F_\delta$ outputs the code of $\delta$.
--
--   This is the heart of the CLS-hardness of quadratic KKT: the gradients of the computed function are exactly those of the mesas, whatever the perturbation, so the perturbations only shift the heights of the mesas.
--
--   **Formalization Note** The paper first builds a circuit with gates $+,-,\times c,\min,\max,T_{[a,b]}$ (Lemma 5.1) and converts it to $T_{[0,1]}$-gates only (Lemma 5.2); the formal statement is the composite, in which every gate is a perturbed truncation, as in the instance format of linear 2D-KKT (`TLGate`, `tlOutput`). The two Boolean circuits of the paper are given as one circuit `B` whose outputs are their concatenation; the input string is `encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ encCircuit B ++ rest`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Lemma 4.5 (p.29–30), Lemma 5.1 (p.32), Lemma 5.2 (p.32, proved in Appendix B), proof in Sections 5.1–5.3 (Lemmas 5.3–5.10, p.34–44)

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_37.hex_25.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Bool
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem lemma_5_1_robust : ∃ FG Fd : List Bool → List Bool, PolyTime FG ∧ PolyTime Fd ∧
    ∀ (n m : ℕ) (Γ δ' : ℚ) (B : ConstrSOSP.Circuit) (rest : List Bool),
      1 ≤ n → B.WF → 2 * n ≤ B.n → 5 * m ≤ B.n → 12 * ((2 : ℚ) ^ n - 1) ≤ Γ → 0 < δ' →
      (∀ q, 0.45 ≤ circA n m B q ∧ circA n m B q ≤ 0.55) →
      (∀ q i, -0.01 ≤ circG n m B q i ∧ circG n m B q i ≤ 0.01) →
      ∃ (gates : List TLGate) (δ : ℚ),
        FG (encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ ConstrSOSP.encCircuit B ++ rest) =
          encList tlGateCode gates ∧
        Fd (encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ ConstrSOSP.encCircuit B ++ rest) =
          encRat δ ∧
        TLValid gates ∧ 0 < δ ∧
        ∀ π : ℕ → ℝ, (∀ k, |π k| ≤ (δ : ℝ)) →
          ∃ A : Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1) → Fin 5 → ℝ,
            (∀ q i, |A q i - circA n m B q| ≤ (δ' : ℝ)) ∧
            ∀ x : Fin 2 → ℝ, InCube x → tlOutput gates π x = mesaMax (2 ^ n - 1) Γ A (circG n m B) x := by
  sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
