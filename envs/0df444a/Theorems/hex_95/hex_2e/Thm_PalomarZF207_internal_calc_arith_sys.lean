-- Prove2me | Theorems.hex_95.hex_2e.Thm_PalomarZF207_internal_calc_arith_sys
-- name    : PalomarZF207.internal_calc_arith_sys
-- status  : Proved
-- author  : @fl-39
-- created : 2026-11-29T22:02:07.848207+00:00
-- url     : https://prove2.me/theorems/952ec87f-ac6b-5172-bf38-1f8e154c4c7c
-- title:
--   Internal $\omega$-arithmetic, induction, and Hilbert calculus for `InternalProvC` in ZF models
-- statement:
--   In every nonempty model $(V, E)$ of $\mathrm{ZF}$, establishes the internal arithmetic and deductive foundation needed for formalized $\Sigma_1$-completeness of bounded Calculus $\mathcal{C}$: (1) satisfaction of `fArithProvC1Var` agrees with `InternalProvC` at arbitrary (possibly nonstandard) elements of $\omega^V$; (2) internal mathematical induction and strong induction hold for parameter-definable formulas on $\omega^V$, together with transitivity, trichotomy, and predecessor characterization; (3) internal addition, multiplication, Cantor pairing, Calculus $\mathcal{C}$ syntax constructors (`CalcIc`, `CalcUc`, `CalcEc`, `CalcNc`), finite function extension, and standard numerals are total, unique, and satisfy their recursive equations on $\omega^V$; and (4) `InternalProvC` is closed under the classical propositional Hilbert axioms ($K$, $S$, Peirce's law, ex falso quodlibet) and universal instantiation for provable formulas ($\vdash \forall v\,A \implies \vdash A$) at arbitrary internal codes in $\omega^V$.
-- source:
--   J. Chang, Nonhalting and ZF-independence for a 207-state Turing machine (zf207.tex), Sections 5 & 8 (helper sub-theorem for PalomarZF207.provC_sigma1_complete)

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

namespace PalomarZF207

theorem internal_calc_arith_sys :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      (∀ s : Nat → V, eval E PalomarZF207ChiGate.fArithProvC1Var s ↔ PalomarZF207ChiGate.InternalProvC E (s 0)) ∧
      (∀ (n : Nat) (body : Formula), Bound body (n + 1) → ∀ (params : Nat → V),
        (∀ z : V, PalomarZF207History.Empty E z → eval E body (pushValue params z)) →
        (∀ k k' : V, PalomarZF207History.NatObject E k → PalomarZF207History.Succ E k k' →
          eval E body (pushValue params k) → eval E body (pushValue params k')) →
        ∀ k : V, PalomarZF207History.NatObject E k → eval E body (pushValue params k)) ∧
      (∀ (n : Nat) (body : Formula), Bound body (n + 1) → ∀ (params : Nat → V),
        (∀ k : V, PalomarZF207History.NatObject E k →
          (∀ j : V, E j k → eval E body (pushValue params j)) → eval E body (pushValue params k)) →
        ∀ k : V, PalomarZF207History.NatObject E k → eval E body (pushValue params k)) ∧
      ((∀ k j : V, PalomarZF207History.NatObject E k → E j k → PalomarZF207History.NatObject E j) ∧
       (∀ k i j : V, PalomarZF207History.NatObject E k → E i j → E j k → E i k) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → E a b ∨ a = b ∨ E b a) ∧
       (∀ k : V, PalomarZF207History.NatObject E k → PalomarZF207History.Empty E k ∨ ∃ p : V, PalomarZF207History.NatObject E p ∧ PalomarZF207History.Succ E p k) ∧
       (∀ a z : V, PalomarZF207History.NatObject E a → PalomarZF207History.Empty E z → E z a ∨ z = a)) ∧
      ((∃ z : V, PalomarZF207History.Empty E z ∧ PalomarZF207History.NatObject E z) ∧
       (∀ z1 z2 : V, PalomarZF207History.Empty E z1 → PalomarZF207History.Empty E z2 → z1 = z2) ∧
       (∀ a : V, PalomarZF207History.NatObject E a → ∃ b : V, PalomarZF207History.Succ E a b ∧ PalomarZF207History.NatObject E b) ∧
       (∀ a b1 b2 : V, PalomarZF207History.Succ E a b1 → PalomarZF207History.Succ E a b2 → b1 = b2) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → ∃ c : V, PalomarZF207History.Add E a b c) ∧
       (∀ a b c1 c2 : V, PalomarZF207History.Add E a b c1 → PalomarZF207History.Add E a b c2 → c1 = c2) ∧
       (∀ a z : V, PalomarZF207History.NatObject E a → PalomarZF207History.Empty E z → PalomarZF207History.Add E a z a) ∧
       (∀ a b c b' c' : V, PalomarZF207History.Add E a b c → PalomarZF207History.Succ E b b' → PalomarZF207History.Succ E c c' → PalomarZF207History.Add E a b' c') ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → ∃ c : V, PalomarZF207History.Mul E a b c) ∧
       (∀ a b c1 c2 : V, PalomarZF207History.Mul E a b c1 → PalomarZF207History.Mul E a b c2 → c1 = c2) ∧
       (∀ a z : V, PalomarZF207History.NatObject E a → PalomarZF207History.Empty E z → PalomarZF207History.Mul E a z z) ∧
       (∀ a b p b' c : V, PalomarZF207History.Mul E a b p → PalomarZF207History.Succ E b b' → PalomarZF207History.Add E p a c → PalomarZF207History.Mul E a b' c) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → ∃ z : V, PalomarZF207History.Cantor E a b z) ∧
       (∀ a b z1 z2 : V, PalomarZF207History.Cantor E a b z1 → PalomarZF207History.Cantor E a b z2 → z1 = z2) ∧
       (∀ a b : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b →
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcIc E a b r) ∧
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcUc E a b r) ∧
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcEc E a b r) ∧
         (∃ r : V, PalomarZF207History.NatObject E r ∧ PalomarZF207Internal.CalcNc E a r)) ∧
       (∀ k f y k' : V, PalomarZF207History.NatObject E k → PalomarZF207History.FunctionOn E f k → PalomarZF207History.Succ E k k' →
         ∃ f' : V, PalomarZF207History.FunctionOn E f' k' ∧ (∀ i v : V, E i k → (PalomarZF207History.At E f' i v ↔ PalomarZF207History.At E f i v)) ∧ PalomarZF207History.At E f' k y) ∧
       (∀ m : Nat, ∃ x : V, PalomarZF207History.NatObject E x ∧ PalomarZF207History.Numeral E m x) ∧
       (∀ m : Nat, ∀ x y : V, PalomarZF207History.Numeral E m x → PalomarZF207History.Numeral E m y → x = y) ∧
       (∀ a b : Nat, ∀ va vb vr : V, PalomarZF207History.Numeral E a va → PalomarZF207History.Numeral E b vb →
         PalomarZF207History.Numeral E (PalomarZF207Calc.Ic a b) vr → PalomarZF207Internal.CalcIc E va vb vr) ∧
       (∀ a b : Nat, ∀ va vb vr : V, PalomarZF207History.Numeral E a va → PalomarZF207History.Numeral E b vb →
         PalomarZF207History.Numeral E (PalomarZF207Calc.Uc a b) vr → PalomarZF207Internal.CalcUc E va vb vr)) ∧
      ((∀ a b ib iab : V, PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b →
         PalomarZF207Internal.CalcIc E b a ib → PalomarZF207Internal.CalcIc E a ib iab →
         PalomarZF207ChiGate.InternalProvC E iab) ∧
       (∀ a b c ibc iabc iab iac iabac res : V,
         PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b → PalomarZF207History.NatObject E c →
         PalomarZF207Internal.CalcIc E b c ibc → PalomarZF207Internal.CalcIc E a ibc iabc →
         PalomarZF207Internal.CalcIc E a b iab → PalomarZF207Internal.CalcIc E a c iac →
         PalomarZF207Internal.CalcIc E iab iac iabac → PalomarZF207Internal.CalcIc E iabc iabac res →
         PalomarZF207ChiGate.InternalProvC E res) ∧
       (∀ a b iab iaba res : V,
         PalomarZF207History.NatObject E a → PalomarZF207History.NatObject E b →
         PalomarZF207Internal.CalcIc E a b iab → PalomarZF207Internal.CalcIc E iab a iaba →
         PalomarZF207Internal.CalcIc E iaba a res → PalomarZF207ChiGate.InternalProvC E res) ∧
       (∀ one a res : V, PalomarZF207History.Numeral E 1 one → PalomarZF207History.NatObject E a →
         PalomarZF207Internal.CalcIc E one a res → PalomarZF207ChiGate.InternalProvC E res) ∧
       (∀ v a u : V, PalomarZF207History.NatObject E v → PalomarZF207History.NatObject E a →
         PalomarZF207Internal.CalcUc E v a u → PalomarZF207ChiGate.InternalProvC E u →
         PalomarZF207ChiGate.InternalProvC E a)) := by sorry

end PalomarZF207
