-- Prove2me | Theorems.hex_59.hex_2b.Thm_StudentTeacher976_Adaptivity_hierarchy_advice_containment_iff_universal_honest_refuters
-- name    : StudentTeacher976.Adaptivity.hierarchy_advice_containment_iff_universal_honest_refuters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T12:48:43.880408+00:00
-- url     : https://prove2.me/theorems/592bf72c-c8a6-545b-a32b-04e82f9c2ab1
-- title:
--   Universal advised honest refuters characterize decision containment
-- statement:
--   Fix a hierarchy level $i$. The following are equivalent:
--
--   1. The decision containment holds:
--
--   $$\Sigma_{i+1}^p\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   2. Every faithful refutable presentation $P$ of every total polynomially bounded relation $R$ has an exact pointwise honest refuter with original-level polynomial advice. More precisely, for each $R,P$ there is one function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ such that for all input words $x$ and candidate words $y$,
--
--   $$|F(\langle x,y\rangle)|=c_P(|x|),$$
--
--   $$P\bigl(x,y,F(\langle x,y\rangle)\bigr)\ \Longrightarrow\ R(x,y).$$
--
--   Thus, whenever a candidate is invalid, the supplied exact-width reply refutes it. On a valid candidate the reply may be any word of the required width. The function's advice is shared by all pair records of the same encoded length; one program, oracle, polynomial clock and advice bound are fixed before all pairs. The refuter may depend on the chosen presentation, while its program and advice family do not depend on the particular input pair.
--
--   This characterizes the decision assumption needed to supply advised honest refuters for all presentations. It applies to the original class of underlying total relations and preserves exact certificate widths, including zero width and empty inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 (faithful refutable total search and unrestricted counterexample teachers), Theorem1.4 p7 (fixed-level decision containment), §3.1 p19 (one-coordinate form phi(x,z) implies phi(x,y)) and pp20–21 (advised computation). Derived exact characterization of global advised honest-refuter supply; not an assertion that a winning student computes its teacher.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.hierarchy_advice_containment_iff_universal_honest_refuters (i : ℕ) :
    (StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) ↔
      ∀ (R : SearchRelation) (P : RefutablePresentation i R),
        ∃ F : Word→Word,InFPAdvice i F ∧ ∀ x y,
          (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
          (P.test x y (F (tup [x,y])) → R x y) := by sorry
