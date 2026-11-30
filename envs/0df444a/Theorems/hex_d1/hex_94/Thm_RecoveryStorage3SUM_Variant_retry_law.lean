-- Prove2me | Theorems.hex_d1.hex_94.Thm_RecoveryStorage3SUM_Variant_retry_law
-- name    : RecoveryStorage3SUM.Variant.retry_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:13.150298+00:00
-- url     : https://prove2.me/theorems/d194c4d5-e619-5ea0-b143-9871a267270f
-- title:
--   Capped rejection loops
-- statement:
--   Let $s$ be a sampler that is uniform on a finite set $S$, and let $\mathrm{ok}$ be a predicate satisfied by at least half of $S$. Run $J$ independent capped rejection loops, each drawing from $s$ until $\mathrm{ok}$ holds or $N_A$ draws were made, and stop at the first loop that exhausts its draws. For every $g\ge0$ on $J$-tuples,
--
--   $$\mathbb E\bigl[\text{1 on failure, } g(\text{accepted draws}) \text{ on success}\bigr]\le J2^{-N_A}+\mathbb E_{x_1,\dots,x_J\sim S_{\mathrm{ok}}}\bigl[g(x_1,\dots,x_J)\bigr],$$
--
--   where the $x_j$ are independent and uniform on $S_{\mathrm{ok}}=\{x\in S:\mathrm{ok}(x)\}$.
--
--   This bounds the effect of the attempt cap in lines 4–7 of Algorithm 1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1 lines 4–7, p.7

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
open Classical in
/-- **[pure, generic Sampler]** `J` capped rejection loops: failure costs at most `J 2^{-NA}`, and on
success the runs are bounded by the uniform law on `J` independent passing draws. -/
theorem retry_law {β : Type} (s : Sampler β) (S : Finset β)
    (hs : ∀ g : β → ℝ, s.expect g = unifAvg S g) (ok : β → Prop)
    (hpass : (S.card : ℝ) ≤ 2 * ((S.filter ok).card : ℝ)) (J NA : ℕ)
    (g : (Fin J → β) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (seqOpt J (retry s ok NA)).expect (fun o => o.elim 1 g) ≤
      J * (1 / 2 : ℝ) ^ NA + unifAvg (Fintype.piFinset fun _ : Fin J => S.filter ok) g := by sorry

end RecoveryStorage3SUM.Variant
