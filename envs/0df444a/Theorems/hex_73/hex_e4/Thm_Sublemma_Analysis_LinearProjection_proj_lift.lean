-- Prove2me | Theorems.hex_73.hex_e4.Thm_Sublemma_Analysis_LinearProjection_proj_lift
-- name    : Sublemma.Analysis.LinearProjection.proj_lift
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T18:43:17.042372+00:00
-- url     : https://prove2.me/theorems/73e425e5-a082-5743-9543-8fbf814ed5d1
-- title:
--   Coordinate projection is a left inverse to lift
-- statement:
--   $\text{proj}(\text{lift}(v)) = v$ for all $v \in \mathbb{E}^n$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Analysis/LinearProjection.lean

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs

namespace Sublemma.Analysis.LinearProjection
theorem proj_lift {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) : proj (lift v) = v := by sorry
end Sublemma.Analysis.LinearProjection
