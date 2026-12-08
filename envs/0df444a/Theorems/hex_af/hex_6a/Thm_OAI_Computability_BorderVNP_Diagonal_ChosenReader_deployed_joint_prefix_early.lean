-- Prove2me | Theorems.hex_af.hex_6a.Thm_OAI_Computability_BorderVNP_Diagonal_ChosenReader_deployed_joint_prefix_early
-- name    : OAI.Computability.BorderVNP.Diagonal.ChosenReader.deployed_joint_prefix_early
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T22:23:01.408802+00:00
-- url     : https://prove2.me/theorems/af6a9efd-7bfa-5fd7-a95e-052f94dfe516
-- title:
--   The boot dictionary controls the cost of a deployed joint prefix
-- statement:
--   For a deployed signed site and compatible boot dictionary, the prescribed bounds on the publication, scan and routing data bound the cost of each team through the joint prefix selected by that dictionary.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalDeployedJointFront.lean#L58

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
-- OAI.Computability.BorderVNP.DiagonalDeployedJointFront
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine
open ScheduleClock CellMacro.Generator TeamContraction.ProcessorSlots.BootedPinStart

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 9500 in

theorem ChosenReader.deployed_joint_prefix_early :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (_bounds : dir.DestinationBounds)
    (fixed : Routing.Block (R+1)),
    let first := freeStartWith physical r 32 64 rw (k+1)
    let stripe := Allocation.stripe fresh reserve t.size o field off ell
    let bf := fun i : Fin (R+1) => machine.transferFrame i (args i).header (args i).dst
    let loc := fun i : Fin (R+1) => machine.pinLayout i (args i).ibase (args i).hbase (args i).starbase
    ∀ (regions : JointRoom dir first a (signedBootStripe first) stripe)
      (copiesFit : reader.packetBitCount≤r) (memFit : A₀.next<2^rw) (hw : 0<rw) (three : 2<R+1)
      (hdr : 0<L.header) (cap : L.header≤r*link) (bootClock : ∀ u, packetUnitBudget (args u).advice.count rw
        (bf u) (loc u)≤S.limit.val) (col : Fin indexWidth → Bool) (extWire : {v // PositiveExterior machine args col rw v}),
      let selected := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap bootClock
      let crew := selected.2.choose col extWire
      ∀ tuple : PinStart.JointPrefix task.id (fun i => (crew i).start),
      let rr := NativeDemands.rows N cell edgeID portID dir original live task.p.privateGap
      let cpu := fun i : Fin (R+1) => machine.processorFields i col extWire.val (args i).ibase (args i).hbase (args i).starbase
      let sub := fun i : Fin (R+1) => (tuple i).1
      let pinRun := fun i : Fin (R+1) => (crew i).pins (tuple i).1
      let used := fun i : Fin (R+1) => (crew i).used+traceCost (pinRun i).val.1
      let lib := fun i : Fin (R+1) => install SparseExterior.driver (k+1) (crew i).start.routines
      let init := fun i : Fin (R+1) => processorMemory (cpu i) rw
      let Full := fun i : Fin (R+1) => Returns (withStartup pinGeometry) (pub i) (lib i) (registers i) (init i)
      let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
      let geoCost := GeometryAdviceRate.ticks t.size reserve o field rw
      let cost := fun i : Fin (R+1) => jointBudget (packet₀ i).bits.length rw+(bf i).readTicks+2+
        ((pinSetup.slots+17*(op₀ i).layout.count+1)+geoCost)
      let vst := fun i : Fin (R+1) => PinStart.visits task.id (fun j => (crew j).start) (tuple i)
      ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<ar.cells)
    (_privateTail : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (_shape : profile.length=reserve) (_length : header.length=L.header)
    (_ends : ctl+28≤ar.header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs ar.cellStride)<2^rw)
    (_teamCount : ar.teams=R+1) (_processors : 0<r)
    (_guard : SelectedRawWriterRoom ar dir rw exteriorBudget A₀.next reserve t.size o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*dir.teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw A₀.frame link)
    (_fixedBudget : exteriorBudget=TeamScales.exterior ξ r (k+1))
    (_lit : A₀.literal≤TeamScales.literal α (k+1)) (_headerRoom : (L.header:ℝ)≤r*((k+1:ℕ):ℝ)^(24/25:ℝ))
    (_bound : CoreAt α ξ (k+1)) (budget : PhaseCharges)
    (_window : ∀ after : ℕ → ℕ, let lab := LabelIndex.layout A₀.frame after
      lab.cells=ar.cells → lab.cableCount=ar.cables → lab.deliveryCount=rr.length → lab.labels=ar.alphabet →
      2048*(exteriorBudget+(R+1+1)^3+(rr.length+ar.header.d.choose 2)+r+1)≤budget.core ∧
        geoCost+beforeDirectory (R+1) dir.sites dir.entries+
          rawScheduleTicks ar A₀.frame A₀.broadcastBase axis.val R rr.length after≤budget.before)
    (_decoded : ∀ i : Fin (R+1), ∃ (dest : ℕ) (values : Fin o → ℕ) (ret : (Full i)),
      ProfilePaths (withStartup pinGeometry) (crew i).start.guessWidth (pub i) (lib i) (registers i)
        (init i) True (cost i) dest values
        (BootResidence (F:=(cpu i)) A₀ i slot₀ (packet₀ i) (bf i) (args i).advice (pub i) (lib i)
          header (init i) (registers i)) ∧
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub i) ∧
      PublishedPin task dir N cell edgeID portID original live A₀ i slot₀ (packet₀ i) origin task.p.privateGap (bf i)
        header (cpu i) (pub i) (lib i) (sub i) (pinRun i).val.2.1 (pinRun i).val.2.2 ret.val.2.1 ret.val.2.2
          (used i) (traceCost ret.val.1) ∧
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2) ∧
      ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val),
    ∀ u, (crew u).used+traceCost (pinRun u).val.1+traceCost (vst u).profile.val.1+
      traceCost (vst u).routing.val.1≤budget.core+budget.before := by sorry

end Diagonal

end BorderVNP
end Computability
end OAI

end
