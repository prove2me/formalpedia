-- Prove2me | Theorems.hex_cb.hex_8e.Thm_PalomarZF207_provC_fol_and_gate_sent
-- name    : PalomarZF207.provC_fol_and_gate_sent
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-27T18:25:46.454383+00:00
-- url     : https://prove2.me/theorems/cb8e4b54-cc19-4c83-927a-fa836cebf9b4
-- title:
--   Bounded Calculus $\mathcal{C}$ proves ex falso and translates `GateTheory` via $\chi$
-- statement:
--   In the bounded Calculus $\mathcal{C}$ (`ProvCB`, where $\rho_8(a,b,c,u)$ requires $u \le a$), (1) ex falso quodlibet $\mathrm{Ic}(1, a)$ is provable for every code $a \in \mathbb{N}$, and (2) every closed set-theoretic sentence $\varphi$ derivable in first-order natural deduction from the equality axioms and the pointed-hull schema `gateSent` (`GateProvable φ`) has its $\chi$-translation $\chi_0(\varphi)$ provable in `ProvCB`.
-- source:
--   J. Chang, Nonhalting and ZF-independence for a 207-state Turing machine (zf207.tex), Sections 5 & 7 (Lemma 7.1)

import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

namespace PalomarZF207

theorem provC_fol_and_gate_sent :
    (∀ a : Nat, PalomarZF207ChiGate.ProvCB (PalomarZF207Calc.Ic 1 a)) ∧
    (∀ φ : Formula, Closed φ → PalomarZF207ChiGate.GateProvable φ →
      PalomarZF207ChiGate.ProvCB (PalomarZF207ChiGate.chi0 φ)) := by sorry

end PalomarZF207
