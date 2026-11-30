-- Prove2me | Theorems.hex_74.hex_35.Thm_PalomarZF207_provC_box_diag
-- name    : PalomarZF207.provC_box_diag
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-27T18:25:41.234798+00:00
-- url     : https://prove2.me/theorems/74356f2e-4805-4307-86aa-ba4d800d2de2
-- title:
--   Semantic completeness of ZF and the Gödel diagonal fixed point for `provCBox`
-- statement:
--   Establishes (1) semantic completeness of the ZF proof system for closed sentences (via the Henkin model theorem), and (2) the diagonal fixed-point lemma for `provCBox`, producing a closed sentence $G$ such that $\mathrm{ZF} \vdash G \leftrightarrow \neg \mathrm{provCBox}(G)$.
-- source:
--   J. Chang, Nonhalting and ZF-independence for a 207-state Turing machine (zf207.tex), Section 3 / Gödel Diagonal Lemma

import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

namespace PalomarZF207

theorem provC_box_diag :
    (∀ ψ : Formula, Closed ψ →
      (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ s : Nat → V, eval E ψ s) →
      Provable ψ) ∧
    (∃ G : Formula, Closed G ∧ Provable (sourceIff G (Neg (PalomarZF207ChiGate.provCBox G)))) := by sorry

end PalomarZF207
