-- Prove2me | Theorems.hex_90.hex_a2.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_Stage_frozen_node_fixed
-- name    : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.Stage.frozen_node_fixed
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T20:06:04.670765+00:00
-- url     : https://prove2.me/theorems/90a29a7e-3fcd-59f1-8fc0-833c71c782eb
-- title:
--   Frozen nodes encode a round at a fixed edge capacity
-- statement:
--   Fix a normalized stage with the specified edge capacity. Assume that the old sites, endpoints, ports, counts, work and size columns satisfy their input contracts, and that the record, bin and address bounds hold. Evaluating the frozen node frame gives a valid image under its schema for the resulting round of sites.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedFrozenMeasuredFixed.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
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
-- OAI.Computability.BorderVNP.PackedFrozenMeasuredFixed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)

variable {rows : ℕ} (cap : s.rowCount = rows)
local notation3 "orig" => s.slot.trans (finCongr cap).toEmbedding
variable (pop : PublicPopulation.Pins (Fin rows) σ bbits w) (col : Columns σ rows D w)
variable (code : NamedSeed I Bin d' ↪ Fin (2^bbits)) (seed : NamedSeed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e rows n) → SiteShape e (densePack (raw child) (s.slot.trans (finCongr cap).toEmbedding)) (NamedSeed I Bin d'))
variable (oldF : Fields sites rows np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e rows n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (NamedSeed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin rows × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e rows n) → σ)
variable (states : (raw child).layout.Site → Site) (name : NamedSeed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => (outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding).trans
    (finCongr (congrArg (fun t => edgeCapacity e t n) cap)).toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in

theorem frozen_node_fixed (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite orig dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite orig portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := NamedSeed I Bin d') S rows np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by sorry

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end
