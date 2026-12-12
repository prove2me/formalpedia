-- Prove2me | Theorems.hex_76.hex_55.Thm_OptORAM_optorama_item
-- name    : OptORAM.optorama_item
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:24:22.086908+00:00
-- url     : https://prove2.me/theorems/7655f7a9-5707-5ae7-8874-28f9898992f6
-- title:
--   OptORAMa: last hybrid world equals the ideal experiment (item I)
-- statement:
--   For every adversary `A`, horizon `T` and every `P`-simulator `Sim0`: drawing `L ∼ Sim0 (ipI T)`, a uniform oracle `O`, and running the last hybrid world `worldI A T (T / 2^l0 lam) O L` (all tables simulated, `P` simulated) gives exactly the ideal experiment of the simulator `HFinal.SimF hX hC h (QI hX hC h) Sim0` against `A` for `T` accesses, pushed forward along the fixed injective map `WIPub.gI : Option (Hist w) → Option (Hist w × Bool)` (`some hh ↦ some (hh, false)`, `none ↦ none`).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld

-- Rationale: last hybrid = ideal experiment (item I) of the OptORAMa security proof, cut out to keep proof files under 1 MB.

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRelI Headline.Access
  Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

/-- **Item I: the last hybrid is the ideal experiment (piece of `OptORAM.optorama_hard`).** For
every adversary `A`, horizon `T` and `P`-simulator `Sim0`: mixing the last hybrid world
`worldI A T (T / 2^l0) O L` over `L ∼ Sim0 (ipI T)` and a uniform oracle `O` gives exactly the ideal
experiment of the simulator `HFinal.SimF … Sim0`, pushed forward along the injective map `WIPub.gI`. -/
theorem optorama_item (A : Adversary w N) (T : ℕ) (Sim0 : ℕ → PMF (List Trace)) :
    (Sim0 (ipI hX hC h T)).bind (fun L => (PMF.uniformOfFintype (Oracle w)).bind fun O =>
        worldI hX hC h A T (T / 2 ^ l0 lam) O L) =
      (idealExp (HFinal.SimF hX hC h (WRelQ.QI hX hC h) Sim0) A T).map WIPub.gI := by
  sorry

end OptORAM
