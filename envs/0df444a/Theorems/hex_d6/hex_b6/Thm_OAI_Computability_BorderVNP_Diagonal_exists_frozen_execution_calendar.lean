-- Prove2me | Theorems.hex_d6.hex_b6.Thm_OAI_Computability_BorderVNP_Diagonal_exists_frozen_execution_calendar
-- name    : OAI.Computability.BorderVNP.Diagonal.exists_frozen_execution_calendar
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T20:54:26.531936+00:00
-- url     : https://prove2.me/theorems/d6b682d8-89bf-5136-ba2c-ca9e2319d6a2
-- title:
--   One signed schedule supplies uniform execution windows at all sufficiently large lengths
-- statement:
--   Let $G$ be a paid crossing identity of positive shortening length and nonzero dimension over a field $F$ of characteristic $q$, with a scalar map $K\to F$. There is a fixed cube over $K$ of positive block size, an enriched site schedule, epoch scales and a single physical schedule. For every cut, polynomially bounded advice and fixed charge parameters, there exist address constants such that, at all sufficiently large lengths, both the signed schedule and the full execution-window conditions hold. The schedule is chosen before the advice or the reader.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalFrozenExecutionRange.lean#L84

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_81.hex_61.Def_BorderCalendar433D03
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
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
-- OAI.Computability.BorderVNP.DiagonalFrozenExecutionRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover ExternalSew PackedHistoryCircuit.Normalized SelectedSchedule VPVNP TeamScales
open Packing.DeckGrid Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Packing TeamContraction.ProcessorSlots
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k header : ℕ) {hm : 0 < m}










theorem exists_frozen_execution_calendar (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) :
    ∃ cube : FixedCube K, 1 ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∃ scales : EpochScales S (cube.pred+1) 1, ∃ C p coeff A₀ a B₀ b₀ J j : ℕ,
    let g := Fintype.card (G.Entry ⊕ Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) 0
    ∃ b : JointSchedule.{0} scales 2 (max (5*3) p) 1 3076 (breadth+10) 1,
      ∀ cut : ℕ, ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm 8 C A₀ a B₀ b₀ J j coeff addr pow cut f c k factor n ∧
        FrozenExecutionAt cube b φ q f c k 8 (hm:=hm) n := by sorry

end Diagonal

end BorderVNP
end Computability
end OAI

end
