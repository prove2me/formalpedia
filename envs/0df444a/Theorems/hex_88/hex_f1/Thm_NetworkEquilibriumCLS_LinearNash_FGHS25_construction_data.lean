-- Prove2me | Theorems.hex_88.hex_f1.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_construction_data
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.construction_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:39.388833+00:00
-- url     : https://prove2.me/theorems/88f1c634-fba8-58c9-980b-878a92c8ca50
-- title:
--   FGHS25 Prop. 4.1, Construction: scaling and Boolean data circuits
-- statement:
--   **The "Construction" step of the proof of Proposition 4.1 in FGHS25: normalising the 2D-KKT instance and building the Boolean data circuits.**
--
--   Let $C$ be a valid 2D-KKT instance: a well-behaved arithmetic circuit computing $h:[0,1]^2\to\mathbb R$ and $\nabla h$, a precision $\varepsilon>0$ and a constant $L>0$ such that on $[0,1]^2$ the function $h$ is $L$-Lipschitz, $\nabla h$ is $L$-Lipschitz, and $|h(y)-h(x)-\nabla h(x)\cdot(y-x)|\le \tfrac L2\|y-x\|^2$.
--
--   Then in polynomial time one can compute integers $n\ge1$, $m$, rationals $\Gamma,\delta',\varepsilon',c$ and a Boolean circuit $B$ such that, with $N=2^n-1$, $\ell=1/N$ and some real $d$:
--
--   1. (scaling, "without loss of generality" paragraph) $c>0$, $\varepsilon'=c\varepsilon/3$, $cL\le 1/100$, and for all $x\in[0,1]^2$: $0.49\le c\,h(x)+d\le0.51$ and $|c\,\partial_i h(x)|\le 0.001$;
--   2. (grid) $\ell\le c\varepsilon/100$, $\Gamma=12/\ell$, $\delta'=\ell^2/100$;
--   3. (Boolean circuits) $B$ is well formed with at least $2n$ and $5m$ input wires, and the functions $a,g$ it computes on $G=\{0,\ell,\dots,1\}^2$ (encoded as in `FGHS25Bool`) satisfy $a(p)\in[0.45,0.55]$, $g(p)\in[-0.01,0.01]^2$,
--   $$|a(p)-(c\,h(p)+d)|\le \ell^2/100,\qquad \|2g(p)-c\,\nabla h(p)\|_\infty\le \ell/100\qquad(p\in G).$$
--
--   "Polynomial time" means there are polynomial-time maps $P,E$ with $P(\langle C\rangle)=\langle n,m,\Gamma,\delta',B\rangle$ followed by further bits, and $E(\langle C\rangle)=\langle\varepsilon'\rangle$. Note the "half-gradient" trick: $g(p)$ approximates $c\nabla h(p)/2$.
--
--   **Formalization Note** The additive offset $d$ is a real number that need not be computed (the circuit $B$ evaluates $c(h(p)-h(0))+\tfrac12$); the paper's two data circuits are combined into one circuit `B`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4.3, proof of Proposition 4.1: the "without loss of generality" scaling paragraph and the "Construction" paragraph (p.29)

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_37.hex_25.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Bool
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem construction_data : ∃ P E : List Bool → List Bool, PolyTime P ∧ PolyTime E ∧
    ∀ C : FGHS22.KKTInstance, C.Valid →
      ∃ (n m : ℕ) (Γ δ' ε' c : ℚ) (d : ℝ) (B : ConstrSOSP.Circuit) (rest : List Bool),
        P (FGHS22.encKKT C) =
          encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ ConstrSOSP.encCircuit B ++ rest ∧
        E (FGHS22.encKKT C) = encRat ε' ∧
        1 ≤ n ∧ B.WF ∧ 2 * n ≤ B.n ∧ 5 * m ≤ B.n ∧
        Γ = 12 * ((2 : ℚ) ^ n - 1) ∧ δ' = (1 / ((2 : ℚ) ^ n - 1)) ^ 2 / 100 ∧
        0 < c ∧ (ε' : ℝ) = c * C.epsilon / 3 ∧ (c : ℝ) * C.lipschitz ≤ 1 / 100 ∧
        (∀ x : Fin 2 → ℝ, InCube x →
          0.49 ≤ c * FGHS22.kktF C x + d ∧ c * FGHS22.kktF C x + d ≤ 0.51) ∧
        (∀ x : Fin 2 → ℝ, InCube x → ∀ i, |c * FGHS22.kktGrad C x i| ≤ 0.001) ∧
        1 / ((2 ^ n - 1 : ℕ) : ℝ) ≤ c * C.epsilon / 100 ∧
        (∀ q, 0.45 ≤ circA n m B q ∧ circA n m B q ≤ 0.55) ∧
        (∀ q i, -0.01 ≤ circG n m B q i ∧ circG n m B q i ≤ 0.01) ∧
        (∀ q, |circA n m B q - (c * FGHS22.kktF C (gridPt (2 ^ n - 1) q) + d)| ≤
          (1 / ((2 ^ n - 1 : ℕ) : ℝ)) ^ 2 / 100) ∧
        (∀ q i, |2 * circG n m B q i - c * FGHS22.kktGrad C (gridPt (2 ^ n - 1) q) i| ≤
          1 / ((2 ^ n - 1 : ℕ) : ℝ) / 100) := by
  sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
