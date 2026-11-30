-- Prove2me | Theorems.hex_be.hex_3c.Thm_RecoveryStorage3SUM_Certified_certified_agree
-- name    : RecoveryStorage3SUM.Certified.certified_agree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:03:39.700892+00:00
-- url     : https://prove2.me/theorems/be3c4fc1-2703-5a19-8478-cda51878abe6
-- title:
--   All certified runs give the same answer
-- statement:
--   Section 5.3, the query procedure with the check.
--
--   Fix a target $c$. Consider two runs, with primes $p,p'>0$, and let $\mathrm{out}$ and $\mathrm{out}'$ be the outputs of $\mathrm{Recover}$ at the residues of $c$ in the two runs, whatever the inverters answer. If both runs are certified for $c$, then for every query $A'\subseteq A$, $B'\subseteq B$ their values agree:
--   $$z_j(c)=z_{j'}(c).$$
--
--   Hence the answer of the certified data structure does not depend on which certified run it uses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.3, p.16 (query procedure with the check)

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

set_option autoImplicit false

namespace RecoveryStorage3SUM.Certified

open RecoveryStorage3SUM.Adaptive

/-- Section 5.3, p.16: all certified runs give the same answer. If two runs (with primes `p, p' > 0`)
are both certified for the target `c`, their values `z_j(c)` coincide for every query `A′ ⊆ A`,
`B′ ⊆ B`. -/
theorem certified_agree {A : Finset ℤ} {K L K' L' : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (run' : Attempt A K' L') (inv : Fin K → Fin L → ℕ → Option ℕ)
    (inv' : Fin K' → Fin L' → ℕ → Option ℕ) (cap cap' : ℕ) (c : ℤ) (hp : 0 < run.p)
    (hp' : 0 < run'.p)
    (h : Certified A B run.p (recoverOutput B R run inv cap (residue run.p c)) c)
    (h' : Certified A B run'.p (recoverOutput B R run' inv' cap' (residue run'.p c)) c)
    (A' B' : Finset ℤ) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    zValue A' B' run.p (recoverOutput B R run inv cap (residue run.p c)) c =
      zValue A' B' run'.p (recoverOutput B R run' inv' cap' (residue run'.p c)) c := by sorry

end RecoveryStorage3SUM.Certified
