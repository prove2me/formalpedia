-- Prove2me | Theorems.hex_d7.hex_1c.Thm_EFXMultigraph_lemma_G_3_step
-- name    : EFXMultigraph.lemma_G_3_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:09:14.809558+00:00
-- url     : https://prove2.me/theorems/d71c2954-d0e4-5157-98a1-8eeaa4000d23
-- title:
--   Update rule F1 in main case F (Lemma G.3, step form)
-- statement:
--   This is update rule (F1) of main case F (Definition G.2 and Lemma G.3), stated as one step of an algorithm.
--
--   Let $X$ be a height-one allocation and $i,j,k$ agents such that:
--
--   1. $k\neq j$ and $j$ most-resents $i$;
--   2. $k$ is not resented;
--   3. $a_{k,j}\cup D_k(X)\succ_k X_k$ (the inequality of main case F);
--   4. $k$ does not possess $a_{k,j}$;
--   5. every agent other than $k$ holds at most one unit bundle;
--   6. for every resent edge $p\to q$ with $p\neq k$ and $q$ most-resented by $p$, $a_{p,q}\succeq_p A_p(X)\cup X_p$.
--
--   Let $\hat X$ be the assignment of (F1), completed by a value $B$ of $\mathrm{choose}(i)$. Then Reduce Trees$(\hat X,i)$ terminates within $n$ iterations and never gets stuck. Every output $X'$ satisfies:
--
--   - $k,j,i$ are distinct and $X'$ is height-one;
--   - $k$ is not resented;
--   - every agent other than $k$ holds exactly one unit bundle;
--   - $X'_k=a_{k,j}\cup(B_k\setminus E_{k,j})$, and $v_k(X_k)<v_k(X'_k)$;
--   - FP4 and FP5 hold for $(k,u,v)=(k,j,i)$.
--
--   This is the step of the (F1) loop in Lemma G.6; the strict increase of $v_k(X_k)$ over the $n$ possible bundles $a_{k,j}\cup(B_k\setminus E_{k,j})$ bounds the number of steps.
--
--   **Formalization Note** Hypothesis 3 is the form used in the definition of main case F; it is weaker than the form $a_{j,k}\cup D_k(X)\succ_k X_k$ of Definition G.2, because $a_{j,k}\preceq_k a_{k,j}$.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, pp. 60–61, Definition G.2 and Lemma G.3 (with Lemmas 4.3, 4.6)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_3_step {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I) (X : Alloc n m) (i j k : Fin n)
    (hH : IsHeightOne U X) (hkj : k ≠ j) (hji : MostResents U X j i)
    (hk : ¬ IsResented U X k)
    (hlt : I.v k (X k) < I.v k (U.a k j ∪ Dset U X k))
    (hposs : ¬ Possesses I.graph X k j (U.a k j))
    (hone : ∀ x, x ≠ k → HoldsAtMostOneUnit U X x)
    (hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q))
    (B : Finset (Fin m)) (hB : IsChoose U (f1Assign U X i j k) i B) :
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (f1Assign U X i j k) i B) i len Xs roots →
      len ≤ n) ∧
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (f1Assign U X i j k) i B) i len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) → ∃ X' j', BreakTreeStep U (Xs len) (roots len) X' j') ∧
    ∀ X' len, ReduceTreesRun U (Function.update (f1Assign U X i j k) i B) i X' len →
      [k, j, i].Nodup ∧ IsHeightOne U X' ∧ ¬ IsResented U X' k ∧
      (∀ x, x ≠ k → HoldsExactlyOneUnit U X' x) ∧
      X' k = U.a k j ∪ (Bset U k \ I.graph.Eij k j) ∧ I.v k (X k) < I.v k (X' k) ∧
      FP4 U X' j i ∧ FP5 U X' k j i := by sorry

end EFXMultigraph
