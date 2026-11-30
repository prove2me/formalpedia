-- Prove2me | Theorems.hex_da.hex_42.Thm_RecoveryStorage3SUM_Variant_query_ram
-- name    : RecoveryStorage3SUM.Variant.query_ram
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:49.826056+00:00
-- url     : https://prove2.me/theorems/da426805-bd40-42d0-adb6-ea637aec6d56
-- title:
--   A coin-free query program that computes the answers
-- statement:
--   There is a fixed coin-free query program for the word RAM that, for every well-formed stored object and every legal query $(A',B',C')$, halts within $\lceil C(n+2)^{3/2+\varepsilon}\log^e(n+2)\rceil$ steps and outputs, for each target $c\in C'$, the answer of Algorithm 3 computed from the stored object (and in cell $0$ the disjunction of these answers).
--
--   This is the implementation of Algorithm 3 with the query time stated in Theorem 1.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.3, Algorithm 3, p.9; Theorem 1.1, p.2

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[RAM]** A fixed coin-free host query program answers every legal query from the stored words
of any well-formed outcome within `Õ(n^{3/2+ε})` steps, with the answers `targetAns`. -/
theorem query_ram (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H κ q : ℕ) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (Q : List Instr), 0 < C ∧ CoinFree Q ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
      ∀ st, WFStored cfg as bs st →
      ∀ mP : ℤ → BitVec (wordWidth b n), StoredAs (storedWords cfg as bs st) mP →
      ∀ as' bs' cs : List ℤ, LegalQuery H κ q n as bs as' bs' cs → ∀ ω' : Coins, ∃ mQ,
        exec Q ω' (softSteps C (3 / 2 + (cfg.a : ℝ) / cfg.c) e n) 0 0
            (queryMemory (wordWidth b n) mP (queryInput as' bs' cs)) = some mQ ∧
          AnswersAs mQ (targetAns cfg as bs st as'.toFinset bs'.toFinset) cs := by sorry

end RecoveryStorage3SUM.Variant
