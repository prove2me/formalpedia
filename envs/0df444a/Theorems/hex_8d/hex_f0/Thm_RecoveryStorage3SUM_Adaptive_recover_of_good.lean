-- Prove2me | Theorems.hex_8d.hex_f0.Thm_RecoveryStorage3SUM_Adaptive_recover_of_good
-- name    : RecoveryStorage3SUM.Adaptive.recover_of_good
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:12.785481+00:00
-- url     : https://prove2.me/theorems/8df066d3-6aeb-4a8a-821b-b6389e78b884
-- title:
--   Recover outputs the whole unmarked class in a good run with correct inverters
-- statement:
--   Fix a run with prime $p>0$ and partitions $\pi^{(k)}$, and a target $c$ with $r=c\bmod p$. Assume:
--
--   1. every part satisfies $|A^{(k)}_i|\cdot|B|\le 2p$, so all pairs of $A_i^{(k)}\times B$ are domain points of $G_i^{(k)}$;
--   2. every inverter answers every query of $[2p]$ correctly for $G^{(k)}_i$;
--   3. the run is clean for $c$;
--   4. the reading cap is at least $2|M_r|$;
--   5. every first coordinate $a$ of $M_r$ is isolated in some partition: some part $A_i^{(k)}\ni a$ contains no other first coordinate of $M_r$.
--
--   Then $\mathrm{Recover}(r)$ outputs exactly $M_r$.
--
--   This is the deterministic content of Lemmas 4.7, 4.8 and 4.10 (pp.12–13): isolation makes the inverter of the isolated part return a pair with first coordinate $a$, and cleanness bounds the expansion by $2|M_r|$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §4.2, Lemmas 4.7, 4.8, 4.10, pp.12–13

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RecoveryStorage3SUM.Adaptive

theorem recover_of_good {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (c : ℤ) (hp : 0 < run.p)
    (hsize : ∀ k i, (part (run.π k) i).card * B.card ≤ 2 * run.p)
    (hinv : ∀ k i, CorrectInverter (2 * run.p) (paddedMap (part (run.π k) i) B R run.p) (inv k i))
    (hclean : CleanFor B R run.p c)
    (hcap : 2 * (unmarkedClass A B R run.p (residue run.p c)).card ≤ cap)
    (hiso : ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (run.π k) i ∧
        ∀ ab' ∈ unmarkedClass A B R run.p (residue run.p c), ab'.1 ∈ part (run.π k) i → ab'.1 = ab.1) :
    recoverOutput B R run inv cap (residue run.p c) = unmarkedClass A B R run.p (residue run.p c) := by
  sorry

end RecoveryStorage3SUM.Adaptive
