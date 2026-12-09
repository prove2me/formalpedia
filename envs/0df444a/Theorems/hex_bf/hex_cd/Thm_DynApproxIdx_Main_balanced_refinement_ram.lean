-- Prove2me | Theorems.hex_bf.hex_cd.Thm_DynApproxIdx_Main_balanced_refinement_ram
-- name    : DynApproxIdx.Main.balanced_refinement_ram
-- status  : Open
-- author  : @jonas
-- created : 2026-12-09T15:03:32.781286+00:00
-- url     : https://prove2.me/theorems/bfcd8ce9-fc65-5141-96ce-4f62c80325cd
-- title:
--   Word-RAM implementation of two-phase refinement with cost per interval inspection
-- statement:
--   Let $N$ be the number of interval inspections and let $(I,v)$ be the output of the deterministic two-phase refinement on a valid input $(k,m,\lambda,f)$. There are a single oracle word-RAM program and absolute natural constants $D,c_w$ such that at every permitted word width and on every coin tape, the program halts within
--
--   $$D\big((N+\lambda+1)(\lceil\log_2 m\rceil+1)+|I|\big)$$
--
--   instructions. Its output consists of oracle-query triples followed by the answer marker, the interval count, the endpoints of $I$ in order, and $v$. The width threshold is $c_w\lceil\log_2(m+\lambda+3)\rceil$. Weight-indexed lists can maintain the order specified by filtering in the reference algorithm.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, §6.1, Lemma 6.1 and Claim 6.2, pp. 22–23 (PDF pp. 24–25). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_73.hex_c6.Def_DynApproxIdx_Main_BalancedRefinement

namespace DynApproxIdx.Main

theorem balanced_refinement_ram :
    ∃ (P : DynBrooks.Program) (D cw : ℕ),
      ∀ (k m lam : ℕ) (f : ℕ → ℕ → ℕ), IsBMRDInput k m lam f →
        ∀ w : ℕ, cw * Nat.clog 2 (m + lam + 3) ≤ w → ∀ ω : ℕ → BitVec w,
          let ((I, v), visits) := BalancedRefinement.run k m lam f
          ∃ (T : ℕ) (qs : List (ℕ × ℕ)),
            Halted P (oRun P ω k m lam f T).1 ∧
            T ≤ D * ((visits + lam + 1) * (Nat.clog 2 m + 1) + I.length) ∧
            (oRun P ω k m lam f T).1.output =
              (qs.flatMap fun q => [1, q.1, q.2]) ++ [0, I.length] ++
              (I.flatMap fun J => [J.1, J.2]) ++ [v] := by sorry

end DynApproxIdx.Main
