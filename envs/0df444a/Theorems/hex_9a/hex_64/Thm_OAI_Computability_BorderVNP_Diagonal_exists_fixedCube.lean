-- Prove2me | Theorems.hex_9a.hex_64.Thm_OAI_Computability_BorderVNP_Diagonal_exists_fixedCube
-- name    : OAI.Computability.BorderVNP.Diagonal.exists_fixedCube
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:42:11.347605+00:00
-- url     : https://prove2.me/theorems/9a64bd12-e331-5dee-8155-9e0954b30ada
-- title:
--   Fixed cube tables over any field at arbitrarily large block width
-- statement:
--   For every field $K$ and every natural lower bound $B$, there are valid scalar tables for a fixed cube with profile count $h$ and target bit width $b$ satisfying $hb\ge B$. Its dimension $N$ is a power of two. With a positive tolerance $\eta$ satisfying $100(2/\sqrt N+\eta)<10^{-6}$, the cut cost plus selector bits at any positive depth $d$ is bounded by padded size times
--   $$2/\sqrt N+N/d+\eta.$$
--   The tables and tolerance are fixed before the choices of depth, number of blocks and selectors.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalFixedCube.lean#L47

import Mathlib
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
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
-- OAI.Computability.BorderVNP.DiagonalFixedCube
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial


theorem exists_fixedCube (K : Type*) [Field K] (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b := by sorry

end Diagonal

end BorderVNP
end Computability
end OAI

end
