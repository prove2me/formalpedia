-- Prove2me | Theorems.hex_d3.hex_b3.Thm_OAI_Computability_BorderVNP_Diagonal_exists_selected_physical_schedule
-- name    : OAI.Computability.BorderVNP.Diagonal.exists_selected_physical_schedule
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:38:10.018899+00:00
-- url     : https://prove2.me/theorems/d3b37724-ad23-5b83-a640-22040940a6db
-- title:
--   A common schedule for the receipt, length and private cell budgets
-- statement:
--   Fix a paid crossing identity over a field $F$ with positive dimension and shortening parameter. For any field $K$ and minimum block width, choose a fixed cube over $K$ and a site schedule supporting all sufficiently deep enriched executions. For every extra width, there are epoch scales and constants $C,p$ for the receipt circuits. For any prescribed machine-width and cost parameters and upper bound $L>0$, there is a joint schedule with $0<\omega\le L$. The receipt and private cell budgets hold throughout its admissible range. For every cut, at all sufficiently large lengths the length, receipt and private cell bounds hold simultaneously at the scheduled team count.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalSelectedSchedule.lean#L42

import Mathlib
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
-- OAI.Computability.BorderVNP.DiagonalSelectedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized Packing TeamScales Epoch Cover
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical

universe u v w

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m}


theorem exists_selected_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{w} s (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (selectedReceiptAt.{u,v} S s C p) ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
        LengthBudget b cut n ∧ selectedReceiptAt.{u,v} S s C p n r ∧ PrivateCellBudgetAt A T B j H R k n r := by sorry

end Diagonal

end BorderVNP
end Computability
end OAI

end
