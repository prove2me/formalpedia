-- Prove2me | Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
-- name    : Arm64Facts.steps_codeLoaded_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-23T19:14:19.591248+00:00
-- url     : https://prove2.me/theorems/ab37720d-08d3-45d2-aaeb-00f276bd9c85
-- title:
--   AArch64 execution keeps loaded code loaded
-- statement:
--   In the published AArch64 semantics (bundle `Arm64_ISA_Semantics`): if `Steps prog s s'` (the program `prog` runs from state $s$ to state $s'$ in finitely many steps) and the code of some program `prog'` is loaded in the memory of $s$ (`prog'.CodeLoaded s.mem`: its bytes are at `prog'.base`, mapped read-execute, not lazily freed, and the image is aligned and does not wrap), then the code of `prog'` is still loaded in the memory of $s'$.
--
--   The two programs may differ: `prog'` can be any program whose code is in memory, for instance another block of a library that `prog` calls into. The reason is that loaded code is mapped read-execute and so is frozen: instruction stores only write bytes that are writable and not executable, supervisor calls restore every frozen byte, and the semantics lets an extern hook take effect only when it keeps frozen bytes. This is DeepMind's `Steps.codeLoaded` (google-deepmind/code-verification @ 8c8d371f, `arm64-semantics/ProofLib/Invariant.lean`), which follows from their `Steps.keepsFrozen`. It is the fact a proof needs to continue executing its own code after a call into another function returns.
--
--   **Replaces** `Arm64Facts.steps_codeLoaded`. The Lean statement is the same, with the same hypotheses and conclusion, and it elaborates to the identical term. Only the preamble changed: it imports the definitions it uses instead of all of Mathlib, which cost every proof importing the old statement about 6.4 GB of the verifier's 7150 MiB.
-- source:
--   google-deepmind/code-verification @ 8c8d371f (Apache-2.0), arm64-semantics/ProofLib/Invariant.lean, theorem Steps.codeLoaded, https://github.com/google-deepmind/code-verification

import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

namespace Arm64Facts

open Arm64

theorem steps_codeLoaded_v2 {prog prog' : Program} {s s' : State} (h : Steps prog s s')
    (hL : prog'.CodeLoaded s.mem) : prog'.CodeLoaded s'.mem := by
  sorry

end Arm64Facts
