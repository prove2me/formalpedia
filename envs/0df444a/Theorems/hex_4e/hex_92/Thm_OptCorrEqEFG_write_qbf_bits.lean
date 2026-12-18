-- Prove2me | Theorems.hex_4e.hex_92.Thm_OptCorrEqEFG_write_qbf_bits
-- name    : OptCorrEqEFG.write_qbf_bits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:03.389606+00:00
-- url     : https://prove2.me/theorems/4e923b17-c7bd-566e-a1c2-c4e5a8cff0ee
-- title:
--   Polynomial-time generation of the QBF gadget rows
-- statement:
--   On input the explicit CNF code of a quantified Boolean formula $Q$, let $\Phi$ be its padded De Morgan dual in DNF. A deterministic machine outputs the binary encoding of the canonical flat table for $G_\Phi$, with its objective vector and threshold one, in polynomial time. The input lists the prefix and two literal-incidence bits per clause and variable. The output lists the actual nodes and labelled parent edges, with rational numbers represented in binary.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 3, pp. 10–12 and Appendix C.1, pp. 27–29 (the gadget game for Theorem 1).

import Definitions.hex_79.hex_f5.Def_OptCorrEqEFG_QBFFlatData

theorem OptCorrEqEFG.write_qbf_bits :
    Nonempty (Turing.TM2ComputableInPolyTime QBFBackdoor.encCNF (fun t : OptCorrEqEFG.ThrData => t.encBool)
      (fun x => (OptCorrEqEFG.dualGameFormula x).flatThreshold)) := by sorry
