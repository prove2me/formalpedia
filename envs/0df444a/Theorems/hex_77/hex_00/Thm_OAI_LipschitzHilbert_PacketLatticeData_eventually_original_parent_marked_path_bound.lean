-- Prove2me | Theorems.hex_77.hex_00.Thm_OAI_LipschitzHilbert_PacketLatticeData_eventually_original_parent_marked_path_bound
-- name    : OAI.LipschitzHilbert.PacketLatticeData.eventually_original_parent_marked_path_bound
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-29T19:38:25.733855+00:00
-- url     : https://prove2.me/theorems/7700eb70-5a40-4590-a390-87c9b90480a0
-- title:
--   OAI.LipschitzHilbert.PacketLatticeData.eventually_original_parent_marked_path_bound: intermediate lemma from OpenAI, A uniform Hilbert transform estimate for Lipschitz directions (result family 083)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.LipschitzHilbert.main` and `OAI.LipschitzHilbert.uniform_truncation`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A uniform Hilbert transform estimate for Lipschitz directions (result family 083)*, OpenAI Math Release, September 25, 2026, result family 83, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.LipschitzHilbert.PacketLatticeData.eventually_original_parent_marked_path_bound` of [lean/OAI/Analysis/LipschitzHilbert/Packets/PacketDataOriginalParentMarkedPath.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/LipschitzHilbert/Packets/PacketDataOriginalParentMarkedPath.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.LipschitzHilbert.PacketLatticeData`, with `open Filter`, `open scoped BigOperators Topology`):
--
--   ```lean
--   theorem eventually_original_parent_marked_path_bound
--       (q D Cmass qoff A_M : ℝ) (hq : 0 ≤ q) (hD : 0 ≤ D) (hCmass : 0 ≤ Cmass)
--       (hAM : 0 < A_M) (hchoice : 4*(max (3*q+13) (2*q+17)+3/2) ≤ A_M)
--       (Klocal Hlocal : ℕ) :
--       ∀ᶠ L : ℝ in atTop, originalParentMarkedPathBoundAt q D Cmass qoff A_M L Klocal Hlocal
--   ```
--
--   **Definitions.** The statement is written with `OAI.LipschitzHilbert.PacketLatticeData.originalParentMarkedPathBoundAt` (definitions bundle `OAIQ090A000` of this split).
--
--   **Used by.** The proof of `OAI.LipschitzHilbert.PacketLatticeData.eventually_assigned_parent_marked_path_bound` of this split imports it.
-- source:
--   OpenAI, A uniform Hilbert transform estimate for Lipschitz directions (result family 083), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 83; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-uniform-Hilbert-transform-estimate-for-Lipschitz-directions-September-25-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/LipschitzHilbert/Packets/PacketDataOriginalParentMarkedPath.lean (declaration OAI.LipschitzHilbert.PacketLatticeData.eventually_original_parent_marked_path_bound)

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_f9.hex_87.Def_OAIQ090A000

section

attribute [-instance] _root_.OAI.LipschitzHilbert.PacketLatticeData.assignedTopItemFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter
open scoped BigOperators Topology
namespace LipschitzHilbert.PacketLatticeData
attribute [local instance] Classical.propDecidable

theorem eventually_original_parent_marked_path_bound
    (q D Cmass qoff A_M : ℝ) (hq : 0 ≤ q) (hD : 0 ≤ D) (hCmass : 0 ≤ Cmass)
    (hAM : 0 < A_M) (hchoice : 4*(max (3*q+13) (2*q+17)+3/2) ≤ A_M)
    (Klocal Hlocal : ℕ) :
    ∀ᶠ L : ℝ in atTop, originalParentMarkedPathBoundAt q D Cmass qoff A_M L Klocal Hlocal := by
  sorry

end LipschitzHilbert.PacketLatticeData

end

end OAI
end
