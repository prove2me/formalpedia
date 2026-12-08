-- Prove2me | Theorems.hex_87.hex_eb.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_measured_sumBinary
-- name    : OAI.Computability.BorderVNP.CellSparse.Packet.Emit.measured_sumBinary
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:01:47.2727+00:00
-- url     : https://prove2.me/theorems/87eb9a33-d2f4-5770-a230-c469e0ec4764
-- title:
--   A degree-nine cost bound for summing binary weights
-- statement:
--   Let $s$ be the length of the binary encoding of a list of natural numbers. The procedure that sums the list has charge at most $K(s+1)^9$ for a constant $K$ independent of the list. Its charge includes the input and output lengths, running cost and one separator.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellBoxPrimitiveMeter.lean#L94

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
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
-- OAI.Computability.BorderVNP.CellBoxPrimitiveMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000


theorem measured_sumBinary :
    Procedure.Measured (fun l => (Typed.naturals l).length) 9 sumBinary id := by sorry

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
