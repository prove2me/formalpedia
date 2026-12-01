-- Prove2me | Theorems.hex_9f.hex_56.Thm_StudentTeacher976_Adaptivity_sigma_preimage_under_uniform_function
-- name    : StudentTeacher976.Adaptivity.sigma_preimage_under_uniform_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:05:21.496232+00:00
-- url     : https://prove2.me/theorems/9f561917-7c74-53f7-806e-5446d976f921
-- title:
--   Next-level Sigma languages are closed under uniform original-level oracle preimages
-- statement:
--   Let $i\ge0$, let $L\in\Sigma_{i+1}^p$, and let $F\in\mathrm{FP}^{\Sigma_i^p}$ be one globally polynomially clocked word function. Then
--
--   $$F^{-1}(L)=\{x:F(x)\in L\}\in\Sigma_{i+1}^p.$$
--
--   The oracle function and the language's witness verifier may initially use different fixed level-$i$ oracles; uniform composition combines them within the same class. The bound on $F$ is chosen before all inputs. Empty inputs, empty function outputs and zero witness widths are included.
--
--   This closure supports witness-prefix queries and structured-input reductions while preserving the next existential level. It does not reduce a higher-level search function to the original oracle class, and it imposes no hardness or total-search hypothesis.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, Section5.2 Definition5.4 and Section5.5 Theorem5.15, printed pp93 and98–99 (PDF pp5 and10–11), existential witness presentations and deterministic oracle computation. Derived closure under original-level uniform oracle preimages. Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 hierarchy interfaces and Section3.1 p19 witness queries.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sigma_preimage_under_uniform_function (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (F : Word → Word) (hF : InFP i F) : F ⁻¹' L∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
