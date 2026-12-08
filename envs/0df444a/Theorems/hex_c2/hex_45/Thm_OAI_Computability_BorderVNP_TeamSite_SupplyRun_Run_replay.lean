-- Prove2me | Theorems.hex_c2.hex_45.Thm_OAI_Computability_BorderVNP_TeamSite_SupplyRun_Run_replay
-- name    : OAI.Computability.BorderVNP.TeamSite.SupplyRun.Run.replay
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:01:28.913486+00:00
-- url     : https://prove2.me/theorems/c24506d3-b5c3-558f-be4e-254e00aa6a08
-- title:
--   Replaying a supplied processor run consumes exactly its event bits
-- statement:
--   Fix a supplied run, a safe starting clock, a matching stack bank and a ready record buffer with room for the block. For every initial sign and bit suffix, the replay consumes the encoded event bits and preserves the suffix. It reaches the prescribed verdict within the sum of the chunk and closing budgets. Unless the verdict is rejection, the resulting bank has the final clock and the ready buffer has the new event slots appended.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TeamSiteStop.lean#L102

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
-- OAI.Computability.BorderVNP.TeamSiteStop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices
open BurstRAM (Word wordBits)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}


theorem Run.replay (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {supply : Supply} {es : List (Event w)} {v : Verdict} (run : Run P pub lib fuel s c supply es last fin v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t q b, t ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (TeamPrivateFragment.replay (Loop.code P lib)) t (.clock sg (.enter s.pc),chunkBits es++suffix) base (q,suffix) b ∧
      Outcome P lib (chunkSign sg es) last.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last) := by sorry

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end
