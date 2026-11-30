-- Prove2me | Theorems.hex_5b.hex_fa.Thm_RecoveryStorage3SUM_Certified_claim_5_2
-- name    : RecoveryStorage3SUM.Certified.claim_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:16.624615+00:00
-- url     : https://prove2.me/theorems/5bfab496-9075-4bcb-8849-9960a1f47b3d
-- title:
--   Claim 5.2: certified answers are correct
-- statement:
--   Claim 5.2 (Section 5.3).
--
--   Fix a run with prime $p>0$ and a target $c$, let $r=c\bmod p$, and let $\mathrm{out}$ be the output of $\mathrm{Recover}(r)$.
--
--   1. If the run is certified for $c$, its answer is correct: for all $A'\subseteq A$ and $B'\subseteq B$,
--   $$z_j(c)>0\iff \exists\,a\in A',\ b\in B'\ \text{with}\ a+b=c.$$
--   2. If the run is clean for $c$ (no marked value other than $c$ is congruent to $c$) and $\mathrm{Recover}(r)$ outputs all of $M_r$, then the run is certified for $c$.
--
--   Together with Corollary 4.11, the second part shows that after a successful preprocessing the certified data structure never reports failure, while the first part shows that it never gives a wrong answer.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.3 (Certified answers), pp.14-16

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

set_option autoImplicit false

namespace RecoveryStorage3SUM.Certified

open RecoveryStorage3SUM.Adaptive

/-- Claim 5.2, p.16. Let `out` be the output of `Recover(r)` for `r = c mod p`. If the run is
certified for `c`, its answer `z_j(c) > 0` is correct for every query `A′ ⊆ A`, `B′ ⊆ B`. If the
run is clean for `c` and `Recover(r)` outputs all of `M_r`, the run is certified for `c`. -/
theorem claim_5_2 {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p) :
    (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c →
      ∀ A' B' : Finset ℤ, A' ⊆ A → B' ⊆ B →
        (0 < zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c ↔
          ∃ a ∈ A', ∃ b ∈ B', a + b = c)) ∧
    (CleanFor B R run.p c →
      recoverOutput B R run inv cap (residue run.p c) = unmarkedClass A B R run.p (residue run.p c) →
      Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c) := by sorry

end RecoveryStorage3SUM.Certified
