-- Prove2me | Theorems.hex_c6.hex_d9.Thm_RecoveryStorage3SUM_Variant_prep_ram
-- name    : RecoveryStorage3SUM.Variant.prep_ram
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:36.01532+00:00
-- url     : https://prove2.me/theorems/c6d90033-b3d2-4ed6-ae12-bba053881c6c
-- title:
--   A preprocessing program that realizes the sampler
-- statement:
--   There is a fixed preprocessing program for the word RAM that, for every legal input and every coin sequence, executes its coin instructions exactly as the preprocessing sampler draws, halts within $\lceil C(n+2)^2\log^e(n+2)\rceil$ steps, and leaves in memory exactly the stored words of the sampled object (cell $0$ holds the bit length, the following cells the words).
--
--   This is the implementation of Algorithm 1 with the running time stated in Theorem 1.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7; Theorem 1.1, p.2

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[RAM]** A fixed host preprocessing program draws its coins exactly as `prepSampler` and halts
within `Õ(n²)` steps on every coin sequence, storing exactly `storedWords` of the outcome. -/
theorem prep_ram (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H κ : ℕ) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (e : ℕ) (C : ℝ) (P : List Instr), 0 < C ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs → ∀ ω : Coins, ∃ mP,
        exec P ω (softSteps C 2 e n) 0 0 (loadWords (wordWidth b n) (prepInput as bs)) = some mP ∧
          StoredAs (storedWords cfg as bs ((prepSampler cfg as bs).run ω 0).1) mP := by sorry

end RecoveryStorage3SUM.Variant
