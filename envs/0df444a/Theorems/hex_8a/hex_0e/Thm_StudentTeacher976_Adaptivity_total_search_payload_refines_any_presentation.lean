-- Prove2me | Theorems.hex_8a.hex_0e.Thm_StudentTeacher976_Adaptivity_total_search_payload_refines_any_presentation
-- name    : StudentTeacher976.Adaptivity.total_search_payload_refines_any_presentation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:27:22.991645+00:00
-- url     : https://prove2.me/theorems/8a0e15b9-2179-5de8-b8c3-1447a87e59d8
-- title:
--   Adjoining a total search payload to any faithful refutation presentation
-- statement:
--   Let $P$ be a level-$i$ refutable presentation of a total search relation $R$, and write $p$ for its refutation-length polynomial. Let $T(x,w)$ be a total search task whose pair-encoding graph lies in $\Delta_{i+1}^p$, with every permitted answer bounded in length by a fixed polynomial $b(|x|)$.
--
--   There is a faithful presentation $Q$ of the same underlying relation $R$, with exact reply width
--
--   $$q(n)=p(n)+2b(n).$$
--
--   A reply stores an old refutation prefix, a unary answer-length field of width $b(n)$, and an answer field of width $b(n)$. If $D_{p,b,x}(z)$ extracts the answer field using that length descriptor, the new test satisfies, for every $x,y,z$,
--
--   $$Q.\varphi(x,y,z)\quad\Longleftrightarrow\quad
--   P.\varphi(x,y,z_{<p(|x|)})\ \lor\ \neg T(x,D_{p,b,x}(z)).$$
--
--   Thus a failing new test supplies both a failing old test and a valid answer to $T$ on the original input. Every old legal refutation can be extended to a new legal refutation by appending a permitted task answer. These extensions exist by totality; their efficient computation is not assumed.
--
--   The decoder takes the initial run of ones in the descriptor as the answer length and truncates the answer field accordingly. The exact formula is specified on all words, including short or malformed reply packets. The representation equivalence quantifies over replies of the prescribed exact width.
--
--   This construction separates the underlying relation from the computational information supplied by a chosen refutation interface. It does not give an efficient refuter for an arbitrary presentation or prove the mission's class separation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 faithful refutable presentations and polynomial answer bounds; Definition1.2 p7 refutations used as subsequent student inputs. Derived presentation construction adjoining an independently total bounded same-level search task to every refutation; generalizes the proved constant-relation refutation encoding.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.total_search_payload_refines_any_presentation (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (T : SearchRelation) (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ w,T x w) (b : Polynomial ℕ)
    (hbound : ∀ x w,T x w → w.length≤b.eval x.length) :
    ∃ Q : RefutablePresentation i R,Q.refutationLength=P.refutationLength+2*b ∧
      ∀ x y z,Q.test x y z ↔
        P.test x y (z.take (P.refutationLength.eval x.length)) ∨
        ¬T x ((z.drop (P.refutationLength.eval x.length+b.eval x.length)).take
          (((z.drop (P.refutationLength.eval x.length)).take (b.eval x.length)).takeWhile id).length) := by sorry
