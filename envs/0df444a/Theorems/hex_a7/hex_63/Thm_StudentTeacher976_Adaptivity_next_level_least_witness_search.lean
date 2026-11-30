-- Prove2me | Theorems.hex_a7.hex_63.Thm_StudentTeacher976_Adaptivity_next_level_least_witness_search
-- name    : StudentTeacher976.Adaptivity.next_level_least_witness_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:56:24.001167+00:00
-- url     : https://prove2.me/theorems/a763a6ea-79f1-5dfd-991c-5091ee8896cd
-- title:
--   Next-level bounded search returns the lexicographically least witness
-- statement:
--   Let $i\ge0$, let $W(x,w)$ be a binary-word predicate whose encoded graph belongs to $\Delta_{i+1}^p$, and let $b$ be a polynomial. There are uniform functions $D,G\in\mathrm{FP}^{\Sigma_{i+1}^p}$ such that, for every input $x$,
--
--   $$
--   \begin{aligned}
--   |G(x)|&=b(|x|),\\
--   D(x)=1&\quad\Longleftrightarrow\quad\exists w\in\{0,1\}^{b(|x|)}\ W(x,w),\\
--   D(x)=1&\quad\Longrightarrow\quad W(x,G(x)),\\
--   |w|=b(|x|)\ \wedge\ W(x,w)&\quad\Longrightarrow\quad G(x)\le_{\mathrm{lex}}w.
--   \end{aligned}
--   $$
--
--   Here $D(x)=1$ means that its first output bit is true, and the lexicographic order uses $0<1$. Thus, whenever a witness exists, $G(x)$ is the least witness of the prescribed exact width. Its width remains exact on all inputs. The empty input and zero witness width are included, and global totality of the witness predicate is not assumed.
--
--   This strengthens the bounded witness-search interface to a canonical witness choice, useful for deterministic teacher constructions and source normalization. The functions use one additional Sigma oracle level; the statement does not compute them in the original student class.
-- source:
--   Barak, Introduction to Theoretical Computer Science, Section16.1, Theorem16.1 and Algorithm16.2, printedpp.503–505/PDFpp.3–5, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf. Derived exact-width oracle-relative canonical-choice refinement of its zero-first prefix self-reduction, with a separate existence indicator. Supporting use in Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976, Definitions1.1–1.2 pp.6–7 and Section3.1 pp.19–20, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Compare Pudlák, Some Relations Between Subsystems of Arithmetic and Complexity of Computations, Section4 printedp.505/PDFp.7, https://users.math.cas.cz/~pudlak/some-relations.pdf, for the stronger next-level oracle simulation of teachers; it is not an original-level translation.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.next_level_least_witness_search (i : ℕ) (W : Word → Word → Prop)
    (hW : {s | ∃ x w,s=tup [x,w] ∧ W x w}∈Delta i) (b : Polynomial ℕ) :
    ∃ D G : Word → Word,InFP (i+1) D ∧ InFP (i+1) G ∧
      ∀ x,(G x).length=b.eval x.length ∧
        ((D x).headD false=true ↔ ∃ w : Word,w.length=b.eval x.length ∧ W x w) ∧
        ((D x).headD false=true → W x (G x)) ∧
        (∀ w : Word,w.length=b.eval x.length → W x w → G x≤w) := by sorry
