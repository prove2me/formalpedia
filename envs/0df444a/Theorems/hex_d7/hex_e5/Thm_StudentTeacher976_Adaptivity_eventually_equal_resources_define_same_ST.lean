-- Prove2me | Theorems.hex_d7.hex_e5.Thm_StudentTeacher976_Adaptivity_eventually_equal_resources_define_same_ST
-- name    : StudentTeacher976.Adaptivity.eventually_equal_resources_define_same_ST
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:07:46.190584+00:00
-- url     : https://prove2.me/theorems/d7e52246-5b96-51cb-88d1-dffed4b5b9f4
-- title:
--   Eventually equal positive resource budgets define the same Student–Teacher class
-- statement:
--   Let $r_1,q_1,r_2,q_2$ be polynomial-time length functions. Assume both effective round and query budgets are positive on every input, using the mission's length-one convention for the empty input. Suppose that beyond a fixed threshold $N$ the two round budgets agree and the two query budgets agree. Then at every hierarchy level,
--
--   $$\mathrm{ST}^{\Sigma_i^p}[r_1,q_1]=\mathrm{ST}^{\Sigma_i^p}[r_2,q_2].$$
--
--   Thus changing finitely many positive resource values does not change the underlying relation class. No monotonicity or unboundedness of the query functions is needed, and no computational hardness assumption is used. Positivity is retained on the exceptional input lengths as well as the common tail.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and AppendixA pp39–40 (sufficiently large input sizes in the uniform conversion). Derived finite-initial-length invariance using the mission eventual resource embedding, totality and fixed finite-table handling of small inputs.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.eventually_equal_resources_define_same_ST (i : ℕ) (r₁ q₁ r₂ q₂ : ℕ → ℕ)
    (hr₁ : PolyTimeLength r₁) (hq₁ : PolyTimeLength q₁)
    (hr₂ : PolyTimeLength r₂) (hq₂ : PolyTimeLength q₂)
    (hrpos₁ : ∀ n,1 ≤ resource r₁ n) (hqpos₁ : ∀ n,1 ≤ resource q₁ n)
    (hrpos₂ : ∀ n,1 ≤ resource r₂ n) (hqpos₂ : ∀ n,1 ≤ resource q₂ n)
    (N : ℕ)
    (heq : ∀ n,N ≤ n → resource r₁ n = resource r₂ n ∧ resource q₁ n = resource q₂ n) :
    ST i r₁ q₁ = ST i r₂ q₂ := by sorry
