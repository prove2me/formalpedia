-- Prove2me | Theorems.hex_cf.hex_f9.Thm_OAI_Computability_BorderVNP_Shortening_PublicDenseReceipt_backend_table_frames
-- name    : OAI.Computability.BorderVNP.Shortening.PublicDenseReceipt.backend_table_frames
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T18:35:59.172694+00:00
-- url     : https://prove2.me/theorems/cff99165-2865-596a-a9cc-32d338f666cb
-- title:
--   Dense packing circuits retain a common table while checking guessed counts
-- statement:
--   Fix prepared bins, a paid identity with positive shortening parameter and the round parameter. There are uniform constants for two Boolean circuits at every compatible positive depth and word width large enough for the seeds, sites and edges. The smaller circuit reads only the shared data. The larger one returns exactly the same numeric table for every choice of count words and also checks the words and supplies the next directory. It satisfies the explicit size bound whenever the depth, key and count widths fit the stated length parameter.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/ShortenPublicDenseReceiptBackend.lean#L185

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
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
-- OAI.Computability.BorderVNP.ShortenPublicDenseReceiptBackend
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicRoundInput PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D n m lev d copies V E w seeds : ℕ} [NeZero D]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)

variable {Data : Type} [Fintype Data]

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in

theorem backend_table_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ pf : Frame (Shared B Data d n copies V E w) (NumericTable B Data d n copies V E w),
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w),
          pf.size ≤ f.size ∧ (∀ x z, f.eval (Sum.elim x z) ∘ Sum.inl = pf.eval x) ∧ (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendTableReads B e P bits level field seed f := by sorry

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end
