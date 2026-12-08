-- Prove2me | Theorems.hex_cc.hex_17.Thm_OAI_Computability_BorderVNP_FieldProcessor_row_leaf
-- name    : OAI.Computability.BorderVNP.FieldProcessor.row_leaf
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:03:42.927767+00:00
-- url     : https://prove2.me/theorems/cc1778c2-ebaa-5894-b007-3dd57b3c488f
-- title:
--   A verified processor row occurs as a leaf of the field-valued replay
-- statement:
--   Suppose a certified row passes its endpoint guard and record check and has a sign. At any clock at least the context cost of the row, the field-valued processor has a replay leaf whose bits encode the row events and whose value is their prescribed row product.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/FiniteProcessorFrames.lean#L41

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
-- OAI.Computability.BorderVNP.FiniteProcessorFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM TeamSite TeamSiteEvents TeamSiteConsistency TeamTapeHandoff
open RAMTape.PublicExprMachine TeamLocalClock
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w teams : ℕ} {F : Type*} [Field F] [Fintype F]


theorem row_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel clock : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out)
    (pass : X.guard out = true) (sorted : X.sorted es) (nonzero : (chunkSign (some false) es).isSome = true)
    (budget : X.cost (Processor.Row.nativeCost w m g fuel es) es ≤ clock) :
    (chunkBits es,rowProduct P X.pub lib weights fuel X.frame es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) clock (Processor.start,Fintype.equivFin F 1)
      (StackCompiler.labeledInput Layout.input X.raw) := by sorry

end FieldProcessor

end BorderVNP
end Computability
end OAI

end
