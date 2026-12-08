-- Prove2me | Theorems.hex_8e.hex_c6.Thm_OAI_Computability_BorderVNP_FieldProcessor_lemma7_1
-- name    : OAI.Computability.BorderVNP.FieldProcessor.lemma7_1
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:01:28.724901+00:00
-- url     : https://prove2.me/theorems/8ec62a55-853d-5d4a-ba02-fef34ea06f77
-- title:
--   Finite-field team simulation with a uniform exponent and sublinear interior width
-- statement:
--   Fix natural numbers $D$ and $d$ and real numbers $0<\xi\le\alpha<3$, $\xi<3/2$ and $\gamma>0$. One exponent $\omega>0$ works for all positive team counts up to $2^{n^\omega}$. Eventually the logarithmic width to power $d$ is at most $n^\gamma$, and for each fixed register count and multiplier the corresponding multiple of the interior width is at most $n$. For each fixed finite field, processor, macro library and return weights, every sufficiently large length admits a simulation at the indicated scale. Under the macro running-time hypothesis, the field value equals the native weighted sum and the replay records, checks and row values agree.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/FiniteProcessorScale.lean#L113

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
-- OAI.Computability.BorderVNP.FiniteProcessorScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical

variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)

variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)

set_option maxHeartbeats 1000000 in

theorem lemma7_1 (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        (logWidth teams n:ℝ)^logDegree ≤ (n:ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*Wires.innerWidth teams reg w (Wires.sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k a m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
        (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : Scale (machine P lib weights) pc reg k α ξ teams n other (logWidth teams n^(D+1))
          (Wires.sortExponent (block ξ n)), AtScale P lib weights geo hr) := by sorry

end FieldProcessor

end BorderVNP
end Computability
end OAI

end
