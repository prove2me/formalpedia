-- Prove2me | Theorems.hex_ca.hex_4c.Thm_RecoveryStorage3SUM_FN_fn_ram
-- name    : RecoveryStorage3SUM.FN.fn_ram
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:17.515454+00:00
-- url     : https://prove2.me/theorems/ca4c31a5-2056-4bae-b0b9-92f8fed96a6a
-- title:
--   The rainbow-table inverter on the oracle word RAM
-- statement:
--   Fix $D\ge1$. There are a word width $w=b(\lfloor\log_2(N+2)\rfloor+1)$, constants $C,e$, a preprocessing program $P$, and a coin-free query program $Q$ for the word RAM with an evaluation oracle for $f$, with the following property.
--
--   Let $1\le T\le N$, let $f:[N]\to[N]$, and set $S=C\log^e(N+2)\sqrt{N^3q(f)/T}$. For every coin sequence $\omega$:
--
--   1. $P$, started on $[N,T]$, halts within $\lceil C\log^e(N+2)\,(N+S)\rceil$ steps and stores at most $S$ bits.
--   2. For every $y<N$, $Q$ on the stored string and $y$ halts within $\lceil C\log^e(N+2)\,T\rceil$ steps.
--   3. Its answer equals the answer of the inverter `RecoveryStorage3SUM_FN` to $y$, with coin values $\mathrm{draw}(\omega_i,P)$.
--
--   This is the machine half of Lemma 2.3. Together with the probability bound for the inverter and the coin law, it yields Lemma 2.3.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; Fiat–Naor, SIAM J. Comput. 29(3), 1999, https://doi.org/10.1137/S0097539795280512

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine
import Definitions.hex_53.hex_30.Def_RecoveryStorage3SUM_FN

set_option autoImplicit false

namespace RecoveryStorage3SUM.FN

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem fn_ram (D : ℕ) (hD : 1 ≤ D) :
    ∃ (b e : ℕ) (C : ℝ) (P Q : List OInstr), 0 < b ∧ 0 < C ∧ OCoinFree Q ∧
      ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        let w := wordWidth b N
        let S : ℝ := C * Real.log ((N : ℝ) + 2) ^ e *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
        let TP : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + S)⌉₊
        let TQ : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * (T : ℝ)⌉₊
        ∀ ω : Coins, ∃ mP, oexec N f P ω TP 0 0 (loadWords w [(N : ℤ), (T : ℤ)]) = some mP ∧
          (storedLength mP : ℝ) ≤ S ∧
          ∀ y < N, ∀ ω' : Coins, ∃ m,
            oexec N f Q ω' TQ 0 0 (queryMemory w mP [(y : ℤ)]) = some m ∧
              decodeAnswer m = fnQuery N T D f (fun i => draw (ω i) (params N T D f).P) y := by sorry

end RecoveryStorage3SUM.FN
