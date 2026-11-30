-- Prove2me | Theorems.hex_98.hex_ea.Thm_RecoveryStorage3SUM_PR_mirror_att
-- name    : RecoveryStorage3SUM.PR.mirror_att
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:06.93369+00:00
-- url     : https://prove2.me/theorems/98ea1b92-3bdf-444a-a9cd-6ed09f44926d
-- title:
--   The list-level attempt sampler mirrors the attempt sampler
-- statement:
--   This lemma is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The attempt sampler on index lists, mapped to partitions of $A$, has the same runs (results and coin indices) as the attempt sampler of the specification, through the capped retry loops and the sequence of runs.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-- **[pure, Sampler]** `attemptS` = `attemptL` mapped by `convA`, through `retry`/`seqOpt`. -/
theorem mirror_att (as : List ℤ) (Rp K L : ℕ) (hL : 0 < L)
    (ok : ℕ × (Fin K → as.toFinset → Fin L) → Prop) (J NA : ℕ) (ω : Coins) (c : ℕ) :
    (seqOpt J (retry (attemptS as Rp K L hL) ok NA)).run ω c =
      (((seqOpt J (retry (attemptL as.length Rp K L) (fun x => ok (convA as hL x)) NA)).run ω c).1.map
          (fun f j => convA as hL (f j)),
        ((seqOpt J (retry (attemptL as.length Rp K L) (fun x => ok (convA as hL x)) NA)).run ω c).2) := by sorry

end RecoveryStorage3SUM.PR
