-- Prove2me | Theorems.hex_bf.hex_2d.Thm_FacilityIncompatibilities_UniformMatroid_LS_ls_spec
-- name    : FacilityIncompatibilities.UniformMatroid.LS.ls_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:53:37.512331+00:00
-- url     : https://prove2.me/theorems/bf2d58d2-ad5d-495c-b2a7-ec5a2b02c4f1
-- title:
--   Termination and approximate local optimality of the local search
-- statement:
--   Run the macro machine of the local search (`stepM`, with the true independence-oracle answers of any matroid $M$) from the initial state `initMS a b Kc n m dist F0` with $K_c\ge 2$, assuming the initial evaluation of $V_F$ is feasible and its score is at most $b\sum D + aF_0m$. Then within `Nmacro` macro steps the machine reaches its first done state, whose current set $S$ (a list of length $m$) satisfies:
--
--   1. the stored assignment and score are those of `evalCand` on $S$, and $S$ is feasible;
--   2. no toggle $X=S\triangle\{c\}$, $c<m$, is a feasible improvement:
--   $$\text{$X$ infeasible}\quad\text{or}\quad (K-1)\cdot\mathrm{score}(S)\le K\cdot\mathrm{score}(X).$$
--
--   The score decreases by the factor $(K-1)/K$ at every accepted move, so the number of moves is polynomial, and the search stops after a full round without moves.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; §1.2 (local search, polynomial number of iterations)

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem ls_spec (a b Kc n m : ℕ) {n' : ℕ} (M : Matroid (Fin n')) (dist : List ℕ) (F0 : ℕ)
    (hKc : 2 ≤ Kc)
    (hinit : feasSig (initMS a b Kc n m dist F0).1
        (evalCand M (initMS a b Kc n m dist F0).1 (List.replicate m true)).1 = true ∧
      score a b (initMS a b Kc n m dist F0).1 (List.replicate m true)
        (evalCand M (initMS a b Kc n m dist F0).1 (List.replicate m true)).1 ≤
          b * dist.sum + a * F0 * m) :
    ∃ Nd ≤ Nmacro (initMS a b Kc n m dist F0).1,
      (∀ k < Nd, isDone ((stepM M a b)^[k] (initMS a b Kc n m dist F0)) = false) ∧
      isDone ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)) = true ∧
      ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)).1 = (initMS a b Kc n m dist F0).1 ∧
      ∃ S : List Bool, ((stepM M a b)^[Nd] (initMS a b Kc n m dist F0)).2.2.1 =
          (S, score a b (initMS a b Kc n m dist F0).1 S (evalCand M (initMS a b Kc n m dist F0).1 S).1,
            (evalCand M (initMS a b Kc n m dist F0).1 S).1) ∧
        S.length = m ∧
        feasSig (initMS a b Kc n m dist F0).1 (evalCand M (initMS a b Kc n m dist F0).1 S).1 = true ∧
        ∀ c < m,
          feasSig (initMS a b Kc n m dist F0).1
              (evalCand M (initMS a b Kc n m dist F0).1 (toggle m S c)).1 = false ∨
            ((initMS a b Kc n m dist F0).1.K - 1) *
                score a b (initMS a b Kc n m dist F0).1 S (evalCand M (initMS a b Kc n m dist F0).1 S).1 ≤
              (initMS a b Kc n m dist F0).1.K *
                score a b (initMS a b Kc n m dist F0).1 (toggle m S c)
                  (evalCand M (initMS a b Kc n m dist F0).1 (toggle m S c)).1 := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
