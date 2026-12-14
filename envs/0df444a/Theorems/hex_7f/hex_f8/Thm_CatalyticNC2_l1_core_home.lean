-- Prove2me | Theorems.hex_7f.hex_f8.Thm_CatalyticNC2_l1_core_home
-- name    : CatalyticNC2.l1_core_home
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:20:42.528007+00:00
-- url     : https://prove2.me/theorems/7ff809fd-df73-5cd7-8786-a485ccfebb4a
-- title:
--   The core register program, started with the catalytic head at the origin
-- statement:
--   This is the single contract for the register program that carries out the algorithm of the main tradeoff theorem. The three register-program statements of the mission (for Theorem 1 and for the two parts of Theorem 2) each follow from it by a short setup program.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$, a read-only input head, a head on the catalytic tape and an output. Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   There are one program $\mathrm{core}$ and constants $c_0,k_0$ with the following property. Let the input be $x=p\cdot\operatorname{enc}(I)$ for an arbitrary prefix $p$ and a valid circuit-evaluation instance $I$ with depth bound $D$; let $n=|x|$. Let $b\ge1$ be a slab depth, $L$ a number of slabs with $D\le Lb$, and $w$ a register width with
--
--   $$c_0\bigl(\ell(n)+b+L\lfloor\log_2(b+2)\rfloor\bigr)\le w .$$
--
--   Start the program in any state in which all registers are below $2^w$; register $0$ holds $n+2$, register $1$ holds $b$, register $2$ holds $L$ and register $3$ holds $|p|$; the input head is within the input; the catalytic head is at the first cell; and the catalytic tape has length at least $(L+1)\,n^{k_0}\,2^{k_0b}$. Then the program terminates within
--
--   $$n^{k_0}\,2^{k_0\,(b+L\lfloor\log_2(b+2)\rfloor)}$$
--
--   program steps, with the catalytic tape exactly as at the start and with the value of the designated output gate appended to the output.
--
--   A fixed number of registers of width $w$ is $O(\log n+b+L\log(b+2))$ clean bits, so this is the clean-space, catalytic-space and time accounting of the source, for a slab depth and slab count supplied in registers.
--
--   **Formalization Note** The other registers, the position of the input head and the earlier output are arbitrary at the start. The width is only bounded from below, so the step bound must not depend on $w$; the tape length is only bounded from below, which is why the catalytic head is required to start at the origin. This statement replaces `CatalyticNC2.l1_core`, which allowed the catalytic head to start anywhere on the tape. The statement is not in the source in this form; it packages the algorithm of Sections 2 to 5 for the register language.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Theorem 1, and its proof on p. 8 to 9 (the algorithm as a register program, with $b$ and $L$ given)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

theorem l1_core_home :
    ∃ (core : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c₀ k₀ : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b → I.depthBound ≤ L * b →
          c₀ * (CatalyticMatching.General.logBudget (pre ++ I.encode).length + b +
            L * Nat.log 2 (b + 2)) ≤ w →
          ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
            CatalyticMatching.Impl.RegOK w s →
            s.reg (CatalyticMatching.Impl.rg 0) = (pre ++ I.encode).length + 2 →
            s.reg (CatalyticMatching.Impl.rg 1) = b →
            s.reg (CatalyticMatching.Impl.rg 2) = L →
            s.reg (CatalyticMatching.Impl.rg 3) = pre.length →
            s.ih ≤ (pre ++ I.encode).length + 1 → s.ch = 0 →
            (L + 1) * (pre ++ I.encode).length ^ k₀ * 2 ^ (k₀ * b) ≤ s.cat.length →
            CatalyticMatching.Impl.Terminates (pre ++ I.encode) w core s
              (fun s' => s'.cat = s.cat ∧ s'.out = s.out ++ [I.value])
              ((pre ++ I.encode).length ^ k₀ * 2 ^ (k₀ * (b + L * Nat.log 2 (b + 2)))) := by sorry

end CatalyticNC2
