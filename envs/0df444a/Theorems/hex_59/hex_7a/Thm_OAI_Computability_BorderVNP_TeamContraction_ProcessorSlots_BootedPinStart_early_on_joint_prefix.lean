-- Prove2me | Theorems.hex_59.hex_7a.Thm_OAI_Computability_BorderVNP_TeamContraction_ProcessorSlots_BootedPinStart_early_on_joint_prefix
-- name    : OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.BootedPinStart.early_on_joint_prefix
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T22:04:45.88699+00:00
-- url     : https://prove2.me/theorems/597aa23e-a4ad-5289-9ace-b3593f8b3404
-- title:
--   A joint prefix has a uniform early cost even for rejected reports
-- statement:
--   For a booted prefix with a ready route at the visited memory, the two prescribed length budgets bound every team's early work under the layout, input and space hypotheses, regardless of the later tally decision.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalBootedJointClock.lean#L116

import Mathlib
import Definitions.hex_76.hex_ce.Def_BorderPrefix433D08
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
-- OAI.Computability.BorderVNP.DiagonalBootedJointClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TeamScales Transmission TeamContraction ProcessorSlots Filter Finset

end RoutingISA.Evaluator.ScheduleClock

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing TeamScales Finset ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w}
    {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}

end TeamContraction

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open Routing PackedHistoryCircuit TeamScales Packing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Finset
open RoutingISA.CompactMachine CellMacro.Generator
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {args : Fin (R+1) → UnitAddresses} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {ar : CubeArena.Layout} (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))
    (u : Fin (R+1))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "pins" => (B u).pins
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (B u).start.routines
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase


theorem early_on_joint_prefix {α ξ : ℝ} (bound : CoreAt α ξ n)
    {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire dir pp lp owner origin stride tab row pub
      (fun v => (vst(v)).profile.val.2.2) (fun v => (args v).dst) (fun v => (args v).ibase)
      (fun v => (args v).hbase) (fun v => (args v).starbase) guess)
    (profile : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry)
      (pub u) mac (reg u) (processorMemory F w))
    (spelling : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices=List.ofFn b)
    (geometry count sites : ℕ)
    (paid : traceCost (profile (a u).1).val.1 ≤ jointBudget count w+(f).readTicks+2+
      (pinSetup.slots+17*((f).processors*(f).literal)+1)+geometry)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) mac
      (profile (a u).1).val.2.1 (profile (a u).1).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks dir.entries (R+1) sites)
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {pass : Prop}
    (scheduled : ℕ) (layout : Pins.Layout)
    (clocked : PublicSchedule ar dir pp lp owner decl group layout (pub u) mac directory.val.2.1 directory.val.2.2
      scheduled pass)
    (header : (args u).header=wire.header) (teamNum : (f).teams=tab.teams)
    (linkEq : link=TeamScales.link ξ (R+1) n) (lit : G.program.length+t ≤ literal α n)
    (wc : w≤count) (countFit : count≤r)
    (load : ∀ v : Fin (R+1), (∑ i ∈ range tab.count, endpointWidth (row i) v.val) ≤
      3*r*literal α n+exterior ξ r n/256)
    (budget : PhaseCharges)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+tab.count+r+1) ≤ budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) sites dir.entries+
      scheduled ≤ budget.before) :
    (B u).used+traceCost (pins (a u).1).val.1+traceCost (vst(u)).profile.val.1+traceCost (vst(u)).routing.val.1 ≤
      budget.core+budget.before := by sorry

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
