-- Prove2me | Theorems.hex_5a.hex_7e.Thm_CatalyticLib_machine_program
-- name    : CatalyticLib.machine_program
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:41:22.197937+00:00
-- url     : https://prove2.me/theorems/5a7e9d3f-0042-570d-8ca1-292c37a8538a
-- title:
--   A register program simulating a catalytic machine on a prefix of the tape
-- statement:
--   The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output.
--
--   Let $M$ be a catalytic machine, $R$ a number of registers and $b$ an offset with $b+8\le R$. There are a program $P$ with $R$ registers and a constant $K$, depending only on $M$, $R$ and $b$, with the following property.
--
--   Let $x$ be an input, $\tau$ a catalytic tape and $\ell\le|\tau|$, and suppose $M$ on input $x$ with catalytic tape the first $\ell$ cells of $\tau$ halts after $t$ steps in the configuration $c$, with its work head always below $S$. Let the width $W$ satisfy $S+2\le W$, and let the number of states of $M$ plus $2$ and $\ell+2$ be at most $2^W$. Then from every state whose registers are below $2^W$, whose register $b$ holds $\ell$, whose input head and catalytic head are at the origin and whose catalytic tape is $\tau$, the program halts within $K\,(t+1)$ steps with catalytic tape equal to the catalytic tape of $c$ followed by the cells of $\tau$ beyond $\ell$, with the output of $c$ appended to its output, with its input head and catalytic head where $c$ has them, with every register outside $b,\dots,b+7$ unchanged, and with all registers below $2^W$.
--
--   So a register program can run any catalytic machine on a prefix of its own catalytic tape, with a constant factor in time and the work tape of the machine held in registers.
-- source:
--   Standard simulation lemmas used to prove closure under logspace reductions (composition by recomputation); no single source. Stated for the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

/-- A register program simulating the catalytic machine `M` on the first `ℓ` cells of its
own catalytic tape, with a virtual endmarker at `ℓ`. The program uses the register block
`[base, base + 8)`; register `base` holds `ℓ`. Heads start at the origin; at the end the
heads are where `M` left them, the first `ℓ` cells hold `M`'s final tape and the rest of the
tape is untouched. The constant `K` depends only on `M`, `R` and `base`. -/
theorem machine_program (M : CatalyticMatching.General.Machine) (R base : ℕ) (hR : base + 8 ≤ R) :
    ∃ (P : CatalyticMatching.Impl.Prog R) (K : ℕ),
      ∀ (x τ : List Bool) (ℓ t S W : ℕ) (cfg : CatalyticMatching.General.Configuration M),
        ℓ ≤ τ.length →
        M.run x (τ.take ℓ) t = some cfg → cfg.state = none →
        M.workBound x (τ.take ℓ) t S →
        S + 2 ≤ W → M.states + 2 ≤ 2 ^ W → ℓ + 2 ≤ 2 ^ W →
        ∀ s : CatalyticMatching.Impl.St R,
          (∀ r, s.reg r < 2 ^ W) → s.reg ⟨base, by omega⟩ = ℓ →
          s.ih = 0 → s.ch = 0 → s.cat = τ →
          CatalyticMatching.Impl.Terminates x W P s (fun s' =>
            s'.cat = cfg.catalyst ++ τ.drop ℓ ∧ s'.out = s.out ++ cfg.output ∧
            s'.ih = cfg.inputHead ∧ s'.ch = cfg.catalystHead ∧
            (∀ r : Fin R, (r.val < base ∨ base + 8 ≤ r.val) → s'.reg r = s.reg r) ∧
            (∀ r, s'.reg r < 2 ^ W))
            (K * (t + 1)) := by sorry

end CatalyticLib
