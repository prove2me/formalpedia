-- Prove2me | Theorems.hex_92.hex_b4.Thm_StudentTeacher976_Adaptivity_eventual_resource_embedding
-- name    : StudentTeacher976.Adaptivity.eventual_resource_embedding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:39:28.816711+00:00
-- url     : https://prove2.me/theorems/92b47820-3c0d-5494-bc04-0a8dff740cb9
-- title:
--   Uniform Student–Teacher simulation under eventual resource domination
-- statement:
--   Fix a hierarchy level $i$, a total polynomially bounded relation $R$, and one faithful refutation presentation $P$ of $R$. Let $r_1,q_1,r_2,q_2$ be length functions computable in polynomial time on unary inputs. For the empty-input convention, put $\rho_j(n)=r_j(\max\{1,n\})$ and $\kappa_j(n)=q_j(\max\{1,n\})$.
--
--   Assume the target resources are positive at every length and dominate the source resources at all sufficiently large lengths:
--
--   $$
--   \rho_2(n)\ge1,\quad\kappa_2(n)\ge1\quad(n\ge0),
--   $$
--
--   $$
--   \rho_1(n)\le\rho_2(n),\quad\kappa_1(n)\le\kappa_2(n)\quad(n\ge N)
--   $$
--
--   for one fixed threshold $N$. If a uniform $\mathrm{FP}^{\Sigma_i^p}$ student wins for $P$ with resource functions $(r_1,q_1)$ and has the required batch shape, then another such student wins with resource functions $(r_2,q_2)$:
--
--   $$
--   \exists g\in\mathrm{FP}^{\Sigma_i^p}\quad
--    g\text{ wins for }P\text{ with }(r_2,q_2).
--   $$
--
--   The conclusion keeps the same input, refutation predicate, refutation width and underlying relation. No monotonicity or unboundedness of any resource function is required. Consequently the corresponding relation classes satisfy $\mathrm{ST}^{\Sigma_i^p}[r_1,q_1]\subseteq\mathrm{ST}^{\Sigma_i^p}[r_2,q_2]$. This is a general resource-simulation lemma for Definition 1.2; it does not translate between different presentations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 and Theorem1.3 p.7 (resource comparison), §3.1 pp.19–21. Derived general resource-padding interface for the source model; eventual domination is handled by totality on finitely many exceptional inputs.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.eventual_resource_embedding (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r₁ q₁ r₂ q₂ : ℕ → ℕ)
    (hr₁ : PolyTimeLength r₁) (hq₁ : PolyTimeLength q₁)
    (hr₂ : PolyTimeLength r₂) (hq₂ : PolyTimeLength q₂)
    (hrpos : ∀ n, 1 ≤ resource r₂ n) (hqpos : ∀ n, 1 ≤ resource q₂ n)
    (N : ℕ)
    (hdom : ∀ n, N ≤ n → resource r₁ n ≤ resource r₂ n ∧ resource q₁ n ≤ resource q₂ n)
    (f : Student) (hf : UniformStudent i f)
    (hshape : StudentShape P r₁ q₁ f) (hwin : StudentWins P r₁ q₁ f) :
    ∃ g : Student, UniformStudent i g ∧ StudentShape P r₂ q₂ g ∧ StudentWins P r₂ q₂ g := by sorry
