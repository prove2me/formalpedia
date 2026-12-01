-- Prove2me | Theorems.hex_82.hex_2d.Thm_StudentTeacher976_Adaptivity_two_round_strategy_yields_conditional_positive_certificates
-- name    : StudentTeacher976.Adaptivity.two_round_strategy_yields_conditional_positive_certificates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:46:17.00375+00:00
-- url     : https://prove2.me/theorems/822d0705-dcfd-5d21-8803-3bec9fcb1420
-- title:
--   Exact conditional validity certificates extracted from a two-round strategy
-- statement:
--   Let $P$ be a faithful level-$i$ refutable presentation of a total search relation $R$, and let $f$ be one uniform student winning its two-round, one-query game. Write $b_P$ for the exact refutation-length polynomial. There exist an efficient default $D\in\mathrm{FP}^{\Sigma_i^p}$ and a predicate $V$ with canonical triple language in $\Delta_{i+1}^p$, with the exact formulas
--
--   $$D(x)=f(x,0,\varnothing)_0,$$
--
--   $$V(x,y,z)\Longleftrightarrow\neg\varphi_P(x,D(x),z)\ \land\ y=f(x,1,[[z]])_0.$$
--
--   They satisfy
--
--   $$|z|=b_P(|x|)\land V(x,y,z)\Longrightarrow R(x,y),$$
--
--   and
--
--   $$\neg R(x,D(x))\Longrightarrow\exists y\;\exists z\in\{0,1\}^{b_P(|x|)}\ V(x,y,z).$$
--
--   No StudentShape assumption is needed for this extraction. Internal round numbers are zero and one, corresponding to encoded rounds one and two; a missing zeroth candidate uses the game's empty-word default. All programs are globally polynomially clocked, and the same exact refutation width is retained, including width zero and empty inputs.
--
--   This isolates the positive information supplied by a two-round strategy: certificates are required only where its own first candidate is invalid. It does not certify every valid answer, or extract such certificates from games with an arbitrary larger round budget.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7, specialization to two rounds and one query, together with the faithful representation clause of Definition1.1 p6. Derived exact strategy-dependent conditional-certificate interface for the source universal-history formula; no StudentShape assumption is used.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.two_round_strategy_yields_conditional_positive_certificates (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (f : Student) (hf : UniformStudent i f)
    (hwin : StudentWins P (fun _ => 2) (fun _ => 1) f) :
    ∃ (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      (∀ x,D x=(f x 0 []).getD 0 []) ∧
      (∀ x y z,V x y z ↔
        ¬P.test x ((f x 0 []).getD 0 []) z ∧ y=(f x 1 [[z]]).getD 0 []) ∧
      (∀ x y z,z.length=P.refutationLength.eval x.length → V x y z → R x y) ∧
      (∀ x,¬R x (D x) → ∃ y z,z.length=P.refutationLength.eval x.length ∧ V x y z) := by sorry
