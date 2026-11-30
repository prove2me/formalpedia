-- Prove2me | Theorems.hex_78.hex_61.Thm_IntConeFPT_gls_lex_controller_sep
-- name    : IntConeFPT.gls_lex_controller_sep
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-11-28T09:59:39.540199+00:00
-- url     : https://prove2.me/theorems/7861bfd8-516c-5c77-93d7-368ffe1375e2
-- title:
--   GLS lexicographic column generation as a polynomial-time controller with a pricing oracle (separated cost values)
-- statement:
--   This is the algorithmic content of the lexicographic column generation step of Lemma 5: the algorithm is given as a polynomial-time *controller* that alternates computation with calls to the pricing oracle, in the form required by `IntConeFPT.oracle_loop`.
--
--   **Setting.** Let $T\subseteq\mathbb Z^d\times\mathbb R^k$ be a set of generators, $A\subseteq T$, and $c,s\colon\mathbb R^d\to\mathbb R$ two cost functions of the integer part. The oracle $O$ answers pricing queries: for a rational $\varepsilon\ge0$ and a rational vector $a=(a_x,a_u)$, the query word $\mathrm{ctx}\cdot\mathrm{enc}(\varepsilon)\cdot\mathrm{enc}(a_x)\cdot\mathrm{enc}(a_u)$ is answered by the encoding of a rational generator $g^\ast=(x,u)\in A$ minimizing $c(x)+\varepsilon s(x)-\langle a,g\rangle$ over all $g\in T$, together with the rational values $c(x)$ and $s(x)$; the answer has length at most $|\mathrm{ctx}|^{K}$.
--
--   The target is a rational point $(z,w,n)$ that is either $0$ or satisfies $n>0$ and $(z,w)/n\in\operatorname{conv}(T)$. A fractional representation of the target is a finitely supported $\theta\ge0$ on $T$ with $\sum_g\theta_g\,g=(z,w)$ and $\sum_g\theta_g=n$; its cost is $\sum_g\theta_g c(g)$.
--
--   **Statement.** For every $K$ there are a constant $C$ and a polynomial-time function $\mathrm{step}$ on bit strings such that for all data as above there is an output $o=(\mathrm{val},y,y_0,\mathrm{rep})$ with
--
--   1. $\mathrm{val}\le\sum_g\theta_g c(g)$ for every fractional representation $\theta$ of the target (optimality);
--   2. $\langle y,g\rangle+y_0\le c(g)$ for all $g\in T$ (dual feasibility) and $\mathrm{val}=\langle y,(z,w)\rangle+y_0n$;
--   3. $\mathrm{rep}$ is a list of at most $d+k+1$ pairwise distinct generators of $A$ with positive rational weights that represents the target and has cost $\mathrm{val}$;
--   4. among all fractional representations of cost at most $\mathrm{val}$, $\mathrm{rep}$ has the smallest $s$-cost (lexicographic optimality);
--   5. the encoding of $o$ has length at most $|\mathrm{inp}|^{C}$;
--
--   and a run of the controller with the oracle $O$ on the input $\mathrm{inp}=\mathrm{enc}(d)\cdot\mathrm{enc}(k)\cdot\mathrm{enc}(z)\cdot\mathrm{enc}(w)\cdot\mathrm{enc}(n)\cdot\mathrm{ctx}$: words $\sigma_0=1\cdot\mathrm{inp},\dots,\sigma_R$ with $R\le|\mathrm{inp}|^{C}$ and $|\sigma_i|\le|\mathrm{inp}|^{C}$, where for $i<R$
--
--   $$\mathrm{step}(\mathrm{bits}(\sigma_i))=\mathrm{bits}(\mathrm{frame}(q_i,\mathrm{st}_i)),\qquad \sigma_{i+1}=\mathrm{frame}(\mathrm{st}_i,O(q_i)),$$
--
--   each $q_i$ is a pricing query of length at most $|\mathrm{inp}|^{C}$, and $\mathrm{step}(\mathrm{bits}(\sigma_R))=\mathrm{bits}(3\cdot\mathrm{enc}(d)\cdot\mathrm{enc}(k)\cdot\mathrm{enc}(o))$.
--
--   Together with `IntConeFPT.oracle_loop` this gives `IntConeFPT.gls_lex_oracle`. It isolates the mathematics (the ellipsoid method with the pricing oracle as separation oracle for the dual, exact rounding, a basic optimal primal solution, and the lexicographic perturbation by $\varepsilon s$) from the Turing-machine construction.
--
--   **Formalization Note** Items 1–5 are verbatim the conclusions of `IntConeFPT.gls_lex_oracle`. `bits` writes a letter $a\in\{0,1,2,3\}$ as the two bits $[a\ge2]$, $[a\text{ odd}]$, and `frame x y` is `x.flatMap (fun a => [0, a]) ++ 1 :: y`; both are written out in the statement. The sequences are functions on $\mathbb N$ of which only the indices up to $R$ matter.
--
--   **Corrected answer format.** This is the corrected version of `IntConeFPT.gls_lex_controller`. In the word that reports a generator $(x,u)$ together with the two cost values $c_q$ and $s_q$, the two values are separated by the symbol $3$: the word is $\mathrm{enc}(x,u)\,\mathrm{enc}(c_q)\,3\,\mathrm{enc}(s_q)\,3$. In the original statement the two encodings are concatenated directly, and that word is not uniquely decodable: the pairs $(c_q,s_q)=(1,-2)$ and $(\tfrac13,1)$ have the same encoding $0\,1\,2\,1\,1\,0\,1\,2\,1$. Apart from the separator the statement is unchanged.
-- source:
--   Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization (Springer 1988), Theorem 6.4.9 and Lemma 6.5.15, as applied in Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), proof of Lemma 5, pp.35–36. Controller form of Prove2Me theorem IntConeFPT.gls_lex_oracle (ce4fe83c-f548-56e5-a2a7-af11c6130fe7): conclusions 1–5 are copied from it. Corrected version of Prove2Me theorem IntConeFPT.gls_lex_controller (dffbc452-61c6-4140-897b-1620119041f2): separator between the two reported cost values.

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_d9.hex_2f.Def_OnlineCRS_Combine_encInt
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_bd.hex_d4.Def_OnlineCRS_Combine_encVec
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_79.hex_f4.Def_IntConeFPT_OracleMachine
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

open OnlineCRS.Combine

namespace IntConeFPT

theorem gls_lex_controller_sep :
    ∀ K : ℕ, ∃ C : ℕ, ∃ step : List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime step
        (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) ∧
      ∀ (d k : ℕ) (ctx : List Sym) (T A : Set (Gen d k)) (c s : (Fin d → ℝ) → ℝ),
        A ⊆ T → ∀ O : List Sym → List Sym,
        (∀ (ε : ℚ), 0 ≤ ε → ∀ (ax : Fin d → ℚ) (au : Fin k → ℚ),
          ∃ (x : Fin d → ℤ) (u : Fin k → ℚ) (cq sq : ℚ),
            ratGen x u ∈ A ∧ (cq : ℝ) = c (fun i => (x i : ℝ)) ∧
            (sq : ℝ) = s (fun i => (x i : ℝ)) ∧
            (∀ g ∈ T, (cq : ℝ) + (ε : ℝ) * sq - pairing (ratPair ax au) (ratGen x u).toReal ≤
              c (fun i => (g.1 i : ℝ)) + (ε : ℝ) * s (fun i => (g.1 i : ℝ)) -
                pairing (ratPair ax au) g.toReal) ∧
            (encGen x u ++ encRat cq ++ [3] ++ encRat sq ++ [3]).length ≤ ctx.length ^ K ∧
            O (ctx ++ encRat ε ++ [3] ++ encVec ax ++ encVec au) =
              encGen x u ++ encRat cq ++ [3] ++ encRat sq ++ [3]) →
        ∀ (z : Fin d → ℚ) (w : Fin k → ℚ) (n : ℚ),
          ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) = 0 ∨
            (0 < (n : ℝ) ∧ ((n : ℝ)⁻¹ • (ratPair z w).1, (n : ℝ)⁻¹ • (ratPair z w).2) ∈
              convexHull ℝ (Gen.toReal '' T)) →
          let inp := encNat d ++ [3] ++ encNat k ++ [3] ++ encVec z ++ encVec w ++ encRat n ++ [3] ++ ctx
          ∃ o : ℚ × ((Fin d → ℚ) × (Fin k → ℚ)) × ℚ × List ((Fin d → ℤ) × (Fin k → ℚ) × ℚ),
            (∀ θ : Gen d k →₀ ℝ, IsFracRep T θ ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) →
              (o.1 : ℝ) ≤ fracCost c θ) ∧
            (∀ g ∈ T, pairing (ratPair o.2.1.1 o.2.1.2) g.toReal + (o.2.2.1 : ℝ) ≤
              c (fun i => (g.1 i : ℝ))) ∧
            (o.1 : ℝ) = pairing (ratPair o.2.1.1 o.2.1.2) (ratPair z w) + (o.2.2.1 : ℝ) * n ∧
            o.2.2.2.length ≤ d + k + 1 ∧
            (o.2.2.2.map fun e => (e.1, e.2.1)).Nodup ∧
            (∀ e ∈ o.2.2.2, ratGen e.1 e.2.1 ∈ A ∧ 0 < e.2.2) ∧
            (o.2.2.2.map fun e => (e.2.2 : ℝ) • (ratGen e.1 e.2.1).toReal).sum = ratPair z w ∧
            (o.2.2.2.map fun e => (e.2.2 : ℝ)).sum = n ∧
            (o.2.2.2.map fun e => (e.2.2 : ℝ) * c (fun i => (e.1 i : ℝ))).sum = o.1 ∧
            (∀ θ : Gen d k →₀ ℝ, IsFracRep T θ ((ratPair z w).1, (ratPair z w).2, (n : ℝ)) →
              fracCost c θ ≤ o.1 →
              (o.2.2.2.map fun e => (e.2.2 : ℝ) * s (fun i => (e.1 i : ℝ))).sum ≤ fracCost s θ) ∧
            (encOracle o).length ≤ inp.length ^ C ∧
            ∃ (R : ℕ) (σ q st : ℕ → List Sym),
              R ≤ inp.length ^ C ∧ σ 0 = 1 :: inp ∧
              (∀ i < R,
                step ((σ i).flatMap fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) =
                  (((q i).flatMap (fun a => [(0 : Sym), a]) ++ 1 :: st i).flatMap
                    fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) ∧
                (q i).length ≤ inp.length ^ C ∧
                (∃ (ε : ℚ) (ax : Fin d → ℚ) (au : Fin k → ℚ),
                  0 ≤ ε ∧ q i = ctx ++ encRat ε ++ [3] ++ encVec ax ++ encVec au) ∧
                σ (i + 1) = (st i).flatMap (fun a => [(0 : Sym), a]) ++ 1 :: O (q i)) ∧
              step ((σ R).flatMap fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) =
                ((3 :: (encNat d ++ [3] ++ encNat k ++ [3] ++ encOracle o)).flatMap
                  fun a => [decide (2 ≤ a.1), decide (a.1 % 2 = 1)]) ∧
              ∀ i ≤ R, (σ i).length ≤ inp.length ^ C := by sorry

end IntConeFPT
