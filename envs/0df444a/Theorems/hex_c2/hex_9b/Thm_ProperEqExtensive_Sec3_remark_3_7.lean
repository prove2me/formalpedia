-- Prove2me | Theorems.hex_c2.hex_9b.Thm_ProperEqExtensive_Sec3_remark_3_7
-- name    : ProperEqExtensive.Sec3.remark_3_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:08:56.663163+00:00
-- url     : https://prove2.me/theorems/c29b5239-42a2-55a9-af3b-fab53465d24d
-- title:
--   Remark 3.7: polynomial-time proper equilibria imply $\mathrm P=\mathrm{NP}$
-- statement:
--   If a normal-form proper equilibrium of a polytope game could be computed in polynomial time, then $\mathrm P=\mathrm{NP}$.
--
--   Consider the two-player identical-interest polytope games of Theorem 3.3: player 1's polytope $X=\{x:Ax\le b\}$ is given by explicit rational linear constraints, player 2's pure strategies are $0,1\in\mathbb R$, and the common utility is a multilinear arithmetic circuit. Suppose there is a polynomial-time computable map $\mathcal A$ on binary strings such that for every valid instance $I$ (with vertex set $V_0$ of $X$) the output $\mathcal A(\langle I\rangle)$ is the code of a rational profile $(x,y)\in\mathbb Q^{n_1}\times\mathbb Q$ that is a normal-form proper equilibrium point of $I$. Then
--
--   $$
--   \mathrm{NP}\subseteq\mathrm P,
--   $$
--
--   so $\mathrm P=\mathrm{NP}$, since $\mathrm P\subseteq\mathrm{NP}$ always holds.
--
--   This is the first sentence of Remark 3.7 of the source: "The above result implies that, if a normal-form proper equilibrium can be computed in polynomial time, then $\mathrm P=\mathrm{NP}$." The argument composes the reduction of Theorem 3.3 with $\mathcal A$: in a yes-instance player 2 plays $0$ in every proper equilibrium, and in a no-instance she plays $1$. Reading off player 2's coordinate therefore decides any NP language.
--
--   **Formalization Note** Machines, $\mathrm P$, $\mathrm{NP}$ and polynomial-time computability are those of the platform definitions `CookPvsNP_defs` (one-tape Turing machines, Cook's formulation). The output format is `encRat y ++ encRatVec x`, i.e. player 2's coordinate first, followed by player 1's point, in the platform's self-delimiting binary codes. The conclusion is stated as $\mathrm{NP}(\Sigma)\subseteq\mathrm P(\Sigma)$ for every finite nonempty alphabet $\Sigma$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 3, p. 9 (PDF p. 11), Remark 3.7 (first sentence); uses Theorem 3.3 (p. 8).

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem remark_3_7
    (hA : ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ I : PolyInst, I.Valid → ∀ V0 : Finset (Fin I.n1 → ℝ),
        (V0 : Set (Fin I.n1 → ℝ)) = Set.extremePoints ℝ I.X →
        ∃ (y : ℚ) (x : Fin I.n1 → ℚ), A I.enc = encRat y ++ encRatVec x ∧
          (I.game V0).IsProperEqPoint (I.profile (ratVec x) (y : ℝ))) :
    ∀ (Sym : Type) [Fintype Sym] [Nonempty Sym], CookPvsNP.NP Sym ⊆ CookPvsNP.P Sym := by sorry

end ProperEqExtensive.Sec3
