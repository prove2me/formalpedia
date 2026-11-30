-- Prove2me | Theorems.hex_7f.hex_fd.Thm_StudentTeacher976_Adaptivity_uniform_exact_raw_block_codec
-- name    : StudentTeacher976.Adaptivity.uniform_exact_raw_block_codec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:34:00.495533+00:00
-- url     : https://prove2.me/theorems/7ffd3a88-d2d7-5cb0-aa2f-e5c48c585654
-- title:
--   Uniform raw-block codec at exact construction lengths
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing and unary polynomial-time computable, with
--
--   $$
--   1\le g(s)\le s^{1-\varepsilon}\qquad(s\ge1)
--   $$
--
--   for a real $\varepsilon>0$. There are a constant $d$, unary polynomial-time functions $p,m,u$, and one polynomial-time encoder $E$ and decoder $D$ with the following properties.
--
--   At every length,
--
--   $$
--   1\le p(n)\le(n+1)^d,\qquad m(n)=n\,p(n),\qquad u(m(n))=n,
--   $$
--
--   where $u(s)=s\mathbin{\mathrm{div}}g(\max(1,s))$. The width $p$ is nondecreasing and the raw size $m$ is strictly increasing. For positive $n$, $g(n)\le p(n)=g(m(n))$, and $p(n)$ is the least positive fixed point of $k=g(nk)$. Eventual unboundedness of $g$ transfers to $p$.
--
--   The encoder concatenates its input words, and $D$ is the total canonical raw-block decoder associated with $g$, returning either a tuple or failure. For every positive $n$ and every ordered tuple $X$ of $p(n)$ words of length $n$,
--
--   $$
--   |E(X)|=m(n)=n\,p(n),\qquad D(E(X))=X.
--   $$
--
--   Repeated words are allowed. Both encoding and decoding have actual uniform polynomial-time realizations. The game input is the concatenated word itself, so its resource length has no tuple-encoding overhead. The scalar inverse includes length zero; the tuple round trip is asserted at positive construction lengths.
--
--   **Formalization Note** Successful decoding is represented by `some X`, and the computation predicates use the published list and optional-output machine encodings.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3 p19, raw tuple input length m=n*p(n), and Section3.1 pp19–20 tuple student interface; AppendixA pp39–40, exact size conversion. Derived uniform codec interface using the mission raw concatenation/block decoder, existing native concatenation/division/slicing programs, and exact fixed points.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_exact_raw_block_codec (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m u : ℕ→ℕ)(E : List Word→Word)(D : Word→Option (List Word)),
      PolyTimeLength p ∧ PolyTimeLength m ∧ PolyTimeLength u ∧
      ComputableTidilyInPolyTime E (encList encBits) encBits ∧
      ComputableTidilyInPolyTime D encBits (encOption (encList encBits)) ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀s : ℕ,u s=s/resource g s) ∧ (∀n : ℕ,u (m n)=n) ∧
      (∀X : List Word,E X=X.flatten) ∧ (∀x : Word,D x=blockInput g x) ∧
      (∀n : ℕ,0<n → ∀X : List Word,TupleShape n (p n) X →
        (E X).length=m n ∧ D (E X)=some X) ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by sorry
