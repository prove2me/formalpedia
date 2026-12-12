-- Prove2me | Theorems.hex_cd.hex_6c.Thm_OptORAM_optorama_real_ctrl
-- name    : OptORAM.optorama_real_ctrl
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:24:38.187437+00:00
-- url     : https://prove2.me/theorems/cd6c106b-01a9-5990-96b5-a39a3b2d3d7d
-- title:
--   OptORAMa: real experiment dominates the controller mixture
-- statement:
--   There is a fuel `fuel` such that for every simulator `Sim0` for the inner perfect ORAM `P` (machine `MPv hC h`, chosen from the `perfect_oram_960` field of `hC`, with fuel `fPv hC h`) that is perfectly secure (`Close (realExp MP fP B T) (idealExp Sim0 B T) 0` for every adversary `B` on `NPv N lam` cells and every `T`), every adversary `A`, horizon `T` and history `hh`: Pr[ some hh ] under E_{O uniform} E_{L ∼ Sim0 (ipI T)} cLawI O A L T ≤ Pr[ some hh ] under realExp (MI hX hC h) fuel A T. `MI` is the OptORAMa machine (same as in `optorama_cost`); `ipI T` is the number of `P`-requests issued in `T` accesses; `cLawI O A L T` is the law of the OptORAMa controller run as a "plain-data" program (`PData.νAccM`/`progAccM`) in which `P`'s answers are produced honestly but its trace is replaced by the simulated list `L` (entry `i` of `L` for `P`-request `i`).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge

-- Rationale: real-experiment side of the OptORAMa security proof (run of the machine = controller law with P's traces), cut out to keep proof files under 1 MB.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

/-- **The real run dominates the controller law (piece of `OptORAM.optorama_hard`).** For one fuel,
and for every simulator `Sim0` of the inner perfect ORAM `P` (machine `MPv hC h`, fuel `fPv hC h`)
with error `0`, every adversary `A`, horizon `T` and history `hh`: the probability of `some hh` under
`E_{O uniform} E_{L ∼ Sim0 (ipI T)} cLawI O A L T` (the controller law in which `P`'s traces are
replaced by the simulated list `L`) is at most its probability under the real experiment of the
OptORAMa machine `MI`. -/
theorem optorama_real_ctrl : ∃ fuel : ℕ, ∀ (Sim0 : ℕ → PMF (List Trace)),
    (∀ (B : Adversary w (NPv N lam)) (T : ℕ), Close (realExp (MPv hC h) (fPv hC h) B T) (idealExp Sim0 B T) 0) →
    ∀ (A : Adversary w N) (T : ℕ) (hh : Hist w),
      ((PMF.uniformOfFintype (Oracle w)).bind fun O => (Sim0 (ipI hX hC h T)).bind fun L =>
          cLawI hX hC h O A L T) (some hh) ≤
        realExp (MI hX hC h) fuel A T (some hh) := by
  sorry

end OptORAM
