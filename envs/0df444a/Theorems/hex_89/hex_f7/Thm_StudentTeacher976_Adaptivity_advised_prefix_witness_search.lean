-- Prove2me | Theorems.hex_89.hex_f7.Thm_StudentTeacher976_Adaptivity_advised_prefix_witness_search
-- name    : StudentTeacher976.Adaptivity.advised_prefix_witness_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:30.836135+00:00
-- url     : https://prove2.me/theorems/89f7c0ae-5ee4-562f-b001-32b3aaefd4ef
-- title:
--   Witness extraction from an advised prefix-extension decider
-- statement:
--   Let $i\ge0$, let $W(x,w)$ be a predicate on binary words, and let $b$ be a polynomial with nonnegative integer coefficients. Assume every input has a witness of exactly the prescribed width:
--
--   $$
--   \forall x\;\exists w\in\{0,1\}^{b(|x|)}:\ W(x,w).
--   $$
--
--   Suppose one function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ decides whether an encoded input and prefix can be extended to such a witness:
--
--   $$
--   F(\langle x,p\rangle)_0=1
--   \quad\Longleftrightarrow\quad
--   \exists w\in\{0,1\}^{b(|x|)}:\ p\preceq w\ \land\ W(x,w).
--   $$
--
--   Then there is a function $G$ in the same advised oracle class such that
--
--   $$
--   \forall x:\ |G(x)|=b(|x|)\ \land\ W(x,G(x)).
--   $$
--
--   The final machine, clock, and polynomial advice bound are fixed before all inputs. Its advice depends only on the original input length, even though the prefix queries have varying encoded lengths. Zero-width witnesses and the empty input are included. The prefix-decider hypothesis is explicit; totality alone does not supply it.
--
--   This is the bit-by-bit search-to-decision construction used in the mission's hierarchy-to-advice selector bridge, with the supplied prefix decider isolated from the search implementation.
-- source:
--   Boaz Barak, Introduction to Theoretical Computer Science, §16.1, Theorem16.1 and Algorithm16.2, printedpp.503–505/PDFpp.3–5, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf (compiled12June2023). Prefix-oracle form of the total-input algorithm, generalized to a specified polynomial width and the native advised oracle class via proved composition/iteration. Mission use: Ježil–Tsintsilidas, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1p6 bounded witnesses; Theorem1.4p7 hierarchy/advice interface and §3.1p21 witness recovery.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_prefix_witness_search (i : ℕ) (W : Word → Word → Prop) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ w : Word,w.length=b.eval x.length ∧ W x w)
    (F : Word → Word) (hF : InFPAdvice i F)
    (hFspec : ∀ x p,(F (tup [x,p])).headD false=true ↔
      ∃ w : Word,w.length=b.eval x.length ∧ p=w.take p.length ∧ W x w) :
    ∃ G : Word → Word,InFPAdvice i G ∧
      ∀ x,(G x).length=b.eval x.length ∧ W x (G x) := by sorry
