-- Prove2me | Theorems.hex_ab.hex_d8.Thm_CyclicForrelation_Even_Supplement_odd_fixed_queries_success_bound
-- name    : CyclicForrelation.Even.Supplement.odd_fixed_queries_success_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:49.773594+00:00
-- url     : https://prove2.me/theorems/abd89bd9-75fe-5695-8efa-a2f145fdef21
-- title:
--   Odd collision bound for fixed queries
-- statement:
--   Let $G=\mathbb F_2^n$, $N=2^n$, $H$ the normalized Hadamard matrix, $Q(x)=(-1)^{\sum_{i<j}x_ix_j}$, and $\chi_\eta$ the character with $\eta=1^n$ if $n\equiv1\pmod 4$ and $\eta=0$ otherwise. The odd lift of Construction 2 (proof of Theorem 8) takes the even tuple $g_1,\dots,g_{2m}$ of Construction 2 with final oracle $g_{2m}(y)=B(y)\prod_jA_j(y+t_j)$, multiplies $g_1$ and $g_{2m}$ by $Q$, and appends $f_{2m+1}=Q\chi_\eta$. Take $B\equiv\sigma$, so that $T_{2m+1}=\sigma c_n$. Let $\varepsilon<1/2$, fix a list $L$ of at most $q$ queries and any postprocessing $g$. With uniform shifts, masks and $\sigma$,
--   $$\Pr\big[|g(\text{answers on }L)-\sigma c_n|\le\varepsilon\big]\le\frac12+\frac{(q/m)^m}{2N^{m-1}}.$$
--
--   This is the collision argument of Theorem 4 transferred to odd cycles; it uses $|c_n|\ge1/2>\varepsilon$.
--
--   **Formalization Note** Stated as a count over the seeds of Construction 2.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, pp. 15–16, proof of Theorem 8, Eq. (24) (with Eqs. (13)–(14)).

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Deterministic core of Eq. (24): for the odd lift of Construction 2 (B ≡ σ, so that
T_{2m+1} = σ c_n), a fixed list L of at most q queries and any postprocessing g, with ε < 1/2,
the fraction of seeds on which g is ε-close to σ c_n is at most 1/2 + (q/m)^m / (2N^(m-1)). -/
theorem odd_fixed_queries_success_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε1 : ε < 1 / 2)
    (q : ℕ) (L : List (Fin (2 * m + 1) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    (((Finset.univ.filter (fun s : MultiShiftSeed n m =>
        |g (L.map (fun p => oddPlantedTuple s.1 s.2.1 (fun _ => s.2.2) p.1 p.2)) -
          signValue s.2.2 * capConstant n| ≤ ε)).card : ℕ) : ℝ) ≤
      (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
        (Fintype.card (MultiShiftSeed n m) : ℝ) := by sorry

end CyclicForrelation.Even.Supplement
