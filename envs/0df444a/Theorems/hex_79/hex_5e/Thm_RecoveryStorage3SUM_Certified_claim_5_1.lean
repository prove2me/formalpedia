-- Prove2me | Theorems.hex_79.hex_5e.Thm_RecoveryStorage3SUM_Certified_claim_5_1
-- name    : RecoveryStorage3SUM.Certified.claim_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:17.026173+00:00
-- url     : https://prove2.me/theorems/795e2984-c440-5901-86e4-719f6cbd48cb
-- title:
--   Claim 5.1: the certification check is sound
-- statement:
--   Claim 5.1 (Section 5.3).
--
--   Fix a run with prime $p>0$ and a target $c$, let $r=c\bmod p$, and let $\mathrm{out}$ be the output of $\mathrm{Recover}(r)$, whatever the answers of the inverters. Then
--
--   1. $\widehat\Phi(c)\le\Phi(c)$;
--   2. $\Phi(c)=\widehat\Phi(c)$ holds if and only if $\mathrm{out}$ contains every pair of the class of $r$ whose sum differs from $c$;
--   3. if the run is certified for $c$, then for all $A'\subseteq A$ and $B'\subseteq B$
--   $$z_j(c)=\mathrm{count}_{A'\times B'}(c)=\#\{(a,b)\in A'\times B': a+b=c\}.$$
--
--   This is the soundness half of the certification step: a certified run computes the exact number of solutions for the target.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.3 (Certified answers), pp.14-16

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

set_option autoImplicit false

namespace RecoveryStorage3SUM.Certified

open RecoveryStorage3SUM.Adaptive

/-- Claim 5.1, p.15. Let `out` be the output of `Recover(r)` for `r = c mod p`. Then `Φ̂(c) ≤ Φ(c)`;
equality holds iff `out` contains every pair of the class of `r` whose sum differs from `c`; and if
the run is certified for `c` then `z_j(c) = count_{A′×B′}(c)` for all `A′ ⊆ A`, `B′ ⊆ B`. -/
theorem claim_5_1 {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p) :
    phiHat (recoverOutput B R run inv cap (residue run.p c)) c ≤ phi A B run.p c ∧
      (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c ↔
        ∀ x ∈ resClass A B run.p (residue run.p c), x.1 + x.2 ≠ c →
          x ∈ recoverOutput B R run inv cap (residue run.p c)) ∧
      (Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c →
        ∀ A' B' : Finset ℤ, A' ⊆ A → B' ⊆ B →
          zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c =
            (countIn A' B' c : ℤ)) := by sorry

end RecoveryStorage3SUM.Certified
