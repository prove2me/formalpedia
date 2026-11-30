-- Prove2me | Theorems.hex_b7.hex_12.Thm_StudentTeacher976_Adaptivity_reachable_oracle_advice_simulation
-- name    : StudentTeacher976.Adaptivity.reachable_oracle_advice_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:12:08.514128+00:00
-- url     : https://prove2.me/theorems/b712045c-d83a-5e6d-a961-2f9ba343cb31
-- title:
--   Advice simulation needs correct oracle answers only on the relevant actual queries
-- statement:
--   Let $i\ge0$, let $M$ be a fixed finite-transition-table oracle machine, let $O$ be its oracle, and let $p$ be a polynomial clock. Let $A$ be any set of original inputs, with no decidability assumption on $A$. Suppose a total string program $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ returns the correct oracle bit on every actual oracle query of the original run on inputs in $A$:
--
--   $$
--   x\in A,\quad t<p(|x|),\quad c_t=M^O(x,t),\quad c_t\text{ is a query state}
--   \quad\Longrightarrow\quad
--   \operatorname{firstbit}(F(\operatorname{query}(c_t)))=O(\operatorname{query}(c_t)).
--   $$
--
--   Then there are total programs $D,G\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ such that, for every $x\in A$,
--
--   $$
--   \begin{aligned}
--   D(x)&=[\operatorname{accept}_p(M^O,x)],\\
--   G(x)&=\operatorname{output}(M^O,x,p(|x|)).
--   \end{aligned}
--   $$
--
--   The clocked acceptance bit is true exactly when the result at the clock is acceptance; rejection and absence of a halted result both give false. The second output is the actual work-tape word at that same clock.
--
--   The resulting advised programs are defined on every input, and their agreement with the original oracle run is asserted on $A$. Correctness of $F$ is required only at query states reached by these original runs. Advice remains polynomially bounded and indexed by the original input length, with fixed programs and bounds chosen before the inputs.
--
--   This is the computational interface for a source advice simulation whose reply implementation is justified only along the relevant executions. It does not construct the required query answers or assume that an arbitrary presentation can be normalized.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), Section3.1 Algorithm1 and its known-witness simulation, pp.20–21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived clocked-machine interface for simulations whose correctness is established along the relevant executions, not a separately numbered assertion of the source. Compare Pudlák, Some Relations Between Subsystems of Arithmetic and Complexity of Computations, Section4 printedpp.505–506/PDFpp.7–8, https://users.math.cas.cz/~pudlak/some-relations.pdf. It retains the stated implementation hypothesis and does not replace the source counterexample interface by an unrestricted oracle.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.reachable_oracle_advice_simulation (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (OTM.readBits c.query c.qhi)).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by sorry
