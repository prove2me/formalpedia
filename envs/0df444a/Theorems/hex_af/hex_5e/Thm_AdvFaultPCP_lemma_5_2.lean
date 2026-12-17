-- Prove2me | Theorems.hex_af.hex_5e.Thm_AdvFaultPCP_lemma_5_2
-- name    : AdvFaultPCP.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:39.637342+00:00
-- url     : https://prove2.me/theorems/af5e6c76-9fa5-5ad9-bdf7-c4a22a4a76f9
-- title:
--   Lemma 5.2: the q-ary gates Init, Term, X^a, CX^a, CCX^a with a ∈ F_r restrict to the r-ary gates
-- statement:
--   Let $\iota:\mathbb F_r\hookrightarrow\mathbb F_q$ be a field inclusion. For every $a\in\mathbb F_r$ and every gate $G\in\{\mathrm{Init},\mathrm{Term},X^a,CX^a,CCX^a\}$ with $m_{in}$ input and $m_{out}$ output dits, $G_q\circ\iota^{\sqcup m_{in}}=\iota^{\sqcup m_{out}}\circ G_r$, where $G_q$ is the $q$-ary gate with parameter $\iota(a)$.
--
--   Differences from the source:
--   - encoding: G ∈ {Init, Term, X^a, CX^a, CCX^a} → five conjuncts, one per gate; reason: same statement
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Lemma 5.2, p. 54

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 5.2 (increase alphabet size; arXiv:2608.16860v1, p. 54). Let `ι : F_r ↪ F_q` be a field
inclusion. For every `a ∈ F_r` and every gate `G ∈ {Init, Term, X^a, CX^a, CCX^a}` with `m_in`
input and `m_out` output dits, `G_q ∘ ι^{⊔ m_in} = ι^{⊔ m_out} ∘ G_r`, where `G_q` is the `q`-ary
gate with parameter `ι(a)` (five conjuncts, one per gate). -/
theorem lemma_5_2 {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] (ι : Fr →+* Fq)
    (a : Fr) :
    (∀ x : Fin 0 → Fr, (Gate.init : Gate Fq).f (fun l => ι (x l)) =
      fun k => ι ((Gate.init : Gate Fr).f x k)) ∧
    (∀ x : Fin 1 → Fr, (Gate.term : Gate Fq).f (fun l => ι (x l)) =
      fun k => ι ((Gate.term : Gate Fr).f x k)) ∧
    (∀ x : Fin 1 → Fr, (Gate.X (ι a)).f (fun l => ι (x l)) = fun k => ι ((Gate.X a).f x k)) ∧
    (∀ x : Fin 2 → Fr, (Gate.CX (ι a)).f (fun l => ι (x l)) = fun k => ι ((Gate.CX a).f x k)) ∧
    (∀ x : Fin 3 → Fr, (Gate.CCX (ι a)).f (fun l => ι (x l)) =
      fun k => ι ((Gate.CCX a).f x k)) := by sorry

end AdvFaultPCP
