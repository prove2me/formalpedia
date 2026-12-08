-- Prove2me | Theorems.hex_4d.hex_6b.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_eventually_selected_receipt_work
-- name    : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_selected_receipt_work
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:42:11.49961+00:00
-- url     : https://prove2.me/theorems/4d6b3153-5ec6-5899-bbbd-81bb5307ed38
-- title:
--   A sublinear per-team work bound for the selected receipt circuits
-- statement:
--   Fix a site schedule $S$ for a positive shortening and compatible epoch scales. There are constants $C,p\in\mathbb N$ and $\omega>0$ such that for all sufficiently large input lengths $n$ and all team counts $1\le r\le 2^{n^\omega}$, the selected nodes can be realized for any family of epoch ports and bit widths. At every round their verified circuits satisfy the corresponding row-work bound with constants $C,p$. Including all tree multiplicities the total work satisfies
--   $$W_{\rm tree}<r\,n^{915/1000}.$$
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedSelectedHistoryWork.lean#L50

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
-- OAI.Computability.BorderVNP.PackedSelectedHistoryWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Shortening.Adaptive Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)


theorem eventually_selected_receipt_work (hm : 0 < m) {a x : ℕ} (s : EpochScales S a x) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
        ∃ nodes : ∀ t : Fin T, Nodes S start t w,
          (∀ (t : Fin T) (i : Fin S.rounds),
            let high := S.high (EnrichedOuter.offset S start t)
            SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn (P t) i.val) (bits := width (bits t) S.fanIn i.val)
              (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
              ((2*n*r)^2) (nodes t i)) ∧
          (∀ t i, kernelWork S (nodes t) i ≤ rowWork C (CoverScale.sites (Cube D) start)
            (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
          (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ) := by sorry

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
