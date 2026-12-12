-- Prove2me | Theorems.hex_65.hex_f6.Thm_OptORAM_optorama_bridge
-- name    : OptORAM.optorama_bridge
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:24:21.350826+00:00
-- url     : https://prove2.me/theorems/65f6eb66-ae48-582d-a807-f3e9f7124bd4
-- title:
--   OptORAMa: controller law dominates the first hybrid world
-- statement:
--   # Readback: `OptORAM.optorama_bridge` Imports: Def_OblivRAM, Def_OptORAMMachine, Def_OptORAMWorld, Def_OptORAMBridge. Context and hypotheses as in `optorama_step_noreb` (without the access index). Conclusion: for every history `hh`, Pr[ worldI A T 0 O L = some (hh, false) ] ≤ Pr[ cLawI O A L T = some hh ], i.e. the first hybrid world (all tables real), restricted to non-failing runs, is dominated by the controller law with `P`'s traces from `L`. Role: glues the per-access steps (`optorama_step_noreb`, `optorama_step_reb`) with the initial/final relation facts into the world-vs-controller comparison used by `optorama_hard`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge

-- Rationale: assembles the per-access steps into the world-vs-controller bridge, consumed by optorama_hard.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

/-- **The bridge (piece of `OptORAM.optorama_hard`).** Under the hypotheses of the step pieces, for
every history `hh`: the probability that the first hybrid world `worldI A T 0 O L` ends with
`some (hh, false)` (no failure) is at most the probability of `some hh` under the controller law
`cLawI O A L T`. -/
theorem optorama_bridge (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (hh : Hist w) :
    worldI hX hC h A T 0 O L (some (hh, false)) ≤ cLawI hX hC h O A L T (some hh) := by
  sorry

end OptORAM
