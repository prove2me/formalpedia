-- Prove2me | Theorems.hex_b3.hex_89.Thm_RecoveryStorage3SUM_FN_fn_prep
-- name    : RecoveryStorage3SUM.FN.fn_prep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:01.901942+00:00
-- url     : https://prove2.me/theorems/b389b361-f5ce-4a75-8418-f53d4921f458
-- title:
--   Preprocessing of the rainbow-table inverter on the oracle word RAM
-- statement:
--   Fix $D\ge1$. There is $b_0$ such that every word width multiplier $b\ge b_0$ admits constants $C,e$ and a preprocessing program $P$ for the oracle word RAM with the following property.
--
--   Let $w=b(\lfloor\log_2(N+2)\rfloor+1)$, let $1\le T\le N$, let $f:[N]\to[N]$, and set
--
--   $$S=C\log^e(N+2)\sqrt{N^3q(f)/T}.$$
--
--   For every coin sequence $\omega$, the program $P$ started on $[N,T]$:
--
--   1. halts within $\lceil C\log^e(N+2)(N+S)\rceil$ steps;
--   2. stores at most $S$ bits;
--   3. stores exactly the words of the layout `RecoveryStorage3SUM_FNLayout`, built from the coin values $\mathrm{draw}(\omega_i,P)$.
--
--   This is the preprocessing half of the machine part of Lemma 2.3.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine
import Definitions.hex_07.hex_36.Def_RecoveryStorage3SUM_FNLayout

set_option autoImplicit false

namespace RecoveryStorage3SUM.FN

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem fn_prep (D : ℕ) (hD : 1 ≤ D) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (P : List OInstr), 0 < C ∧
      ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        let w := wordWidth b N
        let S : ℝ := C * Real.log ((N : ℝ) + 2) ^ e *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
        let TP : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + S)⌉₊
        ∀ ω : Coins, ∃ mP, oexec N f P ω TP 0 0 (loadWords w [(N : ℤ), (T : ℤ)]) = some mP ∧
          (storedLength mP : ℝ) ≤ S ∧
          StoredAs (storedList N T D f (fun i => draw (ω i) (params N T D f).P)) mP := by sorry

end RecoveryStorage3SUM.FN
