-- Prove2me | Theorems.hex_7e.hex_eb.Thm_ProperEqExtensive_Sec1_nearNash_reduces_nearPE
-- name    : ProperEqExtensive.Sec1.nearNash_reduces_nearPE
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:20:06.094991+00:00
-- url     : https://prove2.me/theorems/7eeb05f3-e6f5-52c3-ac3e-4f93e48c6cac
-- title:
--   Near-Nash reduces to near-proper equilibrium computation in extensive-form games
-- statement:
--   Computing a $\delta$-near Nash equilibrium of an extensive-form game polynomial-time reduces to computing a $\delta$-near normal-form proper equilibrium, for every class of games.
--
--   Fix a class $\mathcal C$ of extensive-form games. Consider the two search problems whose instances are a game $\Gamma\in\mathcal C$ and a rational precision $\delta>0$:
--
--   1. **near-Nash:** output a rational profile $x$ with $\|x-x^*\|_2\le\delta$ for some Nash equilibrium $x^*$ of $\Gamma$, i.e. a profile $x^*\in\prod_i X_i$ of sequence-form strategies such that no player $i$ gains by deviating to a pure strategy $s_i$: $u_i(s_i,x^*_{-i})\le u_i(x^*)$;
--   2. **near-proper:** output a rational profile $x$ with $\|x-x^*\|_2\le\delta$ for some normal-form proper equilibrium $x^*$ of $\Gamma$.
--
--   Then the near-Nash problem polynomial-time reduces to the near-proper problem: the instance is passed unchanged, and every answer to the near-proper problem is an answer to the near-Nash problem.
--
--   This is the easy direction of the polynomial-time equivalence stated in Theorem 1.3 and in the Conclusions of the source: "we characterized the complexity of computing normal-form proper equilibria in extensive-form games, establishing polynomial-time equivalence to Nash equilibria". Every normal-form proper equilibrium is a Nash equilibrium, so computing proper equilibria is at least as hard as computing Nash equilibria. The other direction is the content of Theorem 5.7.
--
--   **Formalization Note** Search problems, `SearchReduces` (polynomial-time maps on binary strings, with the answer decoder reading the pair (instance, answer)) and `nearPEProblem` are from the platform definitions `ProperEqExtensive_Cx` and `ProperEqExtensive_Seq`. The near-Nash problem is written out in the statement with the same input format and the same convention that malformed inputs accept every answer.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1, Theorem 1.3 (p. 3, PDF p. 5: 'Computing a proper equilibrium of an extensive-form game has the same complexity as computing a Nash equilibrium'), and Section 6, p. 16 (PDF p. 18), first sentence.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec1

open ProperEqExtensive Classical

theorem nearNash_reduces_nearPE (C : EFG → Prop) :
    SearchReduces
      (fun c => {y | (¬ ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ) ∨
        ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ ∧
          ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧
            ∃ xs : Γ.Profile, (∀ i, xs i ∈ (Γ.T i).seqPoly) ∧
              (∀ (i : Fin Γ.n) (s : ↥((Γ.T i).pure)),
                Γ.U i (Function.update xs i (s : Fin (Γ.T i).m → ℝ)) ≤ Γ.U i xs) ∧
              Γ.profDist (Γ.ofRat x) xs ≤ δ})
      (nearPEProblem C) := by sorry

end ProperEqExtensive.Sec1
