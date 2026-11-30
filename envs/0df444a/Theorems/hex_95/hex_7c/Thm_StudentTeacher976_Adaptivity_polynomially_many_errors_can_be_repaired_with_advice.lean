-- Prove2me | Theorems.hex_95.hex_7c.Thm_StudentTeacher976_Adaptivity_polynomially_many_errors_can_be_repaired_with_advice
-- name    : StudentTeacher976.Adaptivity.polynomially_many_errors_can_be_repaired_with_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:41:06.433649+00:00
-- url     : https://prove2.me/theorems/957cdbf6-b58b-5b54-be17-2e40ee3135af
-- title:
--   Polynomially many errors at each length can be repaired with advice
-- statement:
--   Let $L$ be any language and let $f$ be a string-valued decision procedure in deterministic polynomial time with a fixed $\Sigma_i^p$ oracle and polynomial advice. Interpret its first output bit, defaulting to false, as its decision. For each input length $n$, let $C_n$ be a list with polynomially bounded cardinality. Suppose $f$ decides $L$ correctly outside those exceptional inputs:
--
--   $$x\notin C_{|x|}\ \Longrightarrow\ \bigl(x\in L\iff \operatorname{head}(f(x),\mathrm{false})=\mathrm{true}\bigr).$$
--
--   Then
--
--   $$L\in\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   The lists need not be computable, consist of errors, or contain only words of length $n$. No bound on their word lengths is needed: only entries of the input's own length matter. This isolates the polynomial exception-table step used when a simulation decides the language away from a small residual set.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, polynomial residual set Q and Algorithm1, advice membership check in line1 before student simulations in lines2–4. Reusable polynomial-exception repair abstraction; entries outside the input length are discarded, and erroneous baseline bits are corrected by their advice-stored error set.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.polynomially_many_errors_can_be_repaired_with_advice (i : ℕ) (L : Language) (f : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hcorrect : ∀ x : Word,x∉C x.length → (x∈L ↔ (f x).headD false=true)) :
    L∈DeltaPoly i := by sorry
