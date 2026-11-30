-- Prove2me | Theorems.hex_50.hex_7d.Thm_RecoveryStorage3SUM_Adaptive_binom_tail
-- name    : RecoveryStorage3SUM.Adaptive.binom_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:00.852079+00:00
-- url     : https://prove2.me/theorems/507da5d9-6ed6-4ad8-8969-0fba30529eae
-- title:
--   Binomial tail for independent uniform draws
-- statement:
--   Let $S$ be a finite set, $E$ an event on $S$, and draw $x_1,\dots,x_J$ independently and uniformly from $S$. For every $k$,
--
--   $$\Pr\bigl[\,|\{j: E(x_j)\}|\ge k\,\bigr]\le\binom Jk\Pr_{x\in S}[E(x)]^k .$$
--
--   This is the tail bound behind the Chernoff step of Lemma 4.4 (p.11) and the union over runs in Corollary 4.11 (p.13).
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §4.1, proof of Lemma 4.4, p.11

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RecoveryStorage3SUM.Adaptive

open Classical in
theorem binom_tail {α : Type*} (S : Finset α) (E : α → Prop) (J k : ℕ) :
    unifProb (Fintype.piFinset fun _ : Fin J => S)
        (fun x => k ≤ (Finset.univ.filter fun j => E (x j)).card) ≤
      (J.choose k : ℝ) * unifProb S E ^ k := by sorry

end RecoveryStorage3SUM.Adaptive
