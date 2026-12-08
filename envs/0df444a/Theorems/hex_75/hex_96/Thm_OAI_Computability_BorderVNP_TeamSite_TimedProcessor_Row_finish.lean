-- Prove2me | Theorems.hex_75.hex_96.Thm_OAI_Computability_BorderVNP_TeamSite_TimedProcessor_Row_finish
-- name    : OAI.Computability.BorderVNP.TeamSite.TimedProcessor.Row.finish
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T18:47:45.330626+00:00
-- url     : https://prove2.me/theorems/7596cf73-a5fe-5b7a-9d72-d5dc8e8ed9c4
-- title:
--   How a timed processor checks a buffered row and determines its sign
-- statement:
--   Suppose a timed processor consumes the bits of an event row and reaches the endpoint label within the startup and endpoint budget. Assume the routing stacks are ready and the record buffer holds the row. Then the full replay halts before the row cost bound. It reaches a checked label exactly when the endpoint test and the sorting test both pass. Such a label carries the indicated optional sign. Acceptance also requires that sign to be present, in which case it determines the sign of the output.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TeamSiteTimedRowFinish.lean#L21

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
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
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.TeamSiteTimedRowFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff Layout
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))


theorem finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Full} (bound : ticks+1 ≤ X.preludeTicks+Processor.Budget.endpoint r w body)
    (path : StackRuns (replay (code P lib mark)) ticks (.site Processor.start,chunkBits es) initial
      (.site (.block (TeamSite.Endpoint.finishLabel sg ok)),[]) out)
    (route : Processor.RouteReady n X.fields X.primary X.secondary (out ∘ TeamClocked.Port.user))
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ TeamClocked.Port.user ∘ buffer)) :
    Model X (chunkBits es) sg (ok = true ∧ X.sorted es) (X.cost body es) := by sorry

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end
