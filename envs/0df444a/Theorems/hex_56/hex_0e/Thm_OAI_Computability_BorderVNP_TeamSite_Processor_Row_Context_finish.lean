-- Prove2me | Theorems.hex_56.hex_0e.Thm_OAI_Computability_BorderVNP_TeamSite_Processor_Row_Context_finish
-- name    : OAI.Computability.BorderVNP.TeamSite.Processor.Row.Context.finish
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:03:35.409708+00:00
-- url     : https://prove2.me/theorems/560e6f63-9aaf-59dc-a54b-3b27559fc80b
-- title:
--   Completing a processor replay preserves the checked verdict and sign
-- statement:
--   Suppose the endpoint replay for an event list terminates within its startup and body allowance and the output buffer contains the prescribed record slots. The whole processor halts within the context's cost bound. Its check passes exactly when the endpoint succeeded and the records pass the sorting check. Acceptance additionally requires a sign to be present, and an accepting label carries that sign.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TeamSiteProcessorRow.lean#L116

import Mathlib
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
-- OAI.Computability.BorderVNP.TeamSiteProcessorRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeSorting TeamTapeHandoff
open scoped Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}

variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)


theorem Context.finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Stacks (Endpoint.Port r k (m*g))}
    (bound : ticks ≤ TeamLocalClock.Startup.budget r w+1+body+(7*r+45)*(w+1))
    (ep : StackRuns (replay (Endpoint.code P lib)) ticks (.startup X.last (TeamLocalClock.Startup.entry p r),chunkBits es)
      (X.base ∘ endpoint) (Endpoint.finishLabel sg ok,[]) out)
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es)
      (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer)) :
    X.Model (chunkBits es) sg (ok=true ∧ X.sorted es) (X.cost body es) := by sorry

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end
