-- Prove2me | Theorems.hex_89.hex_55.Thm_OAI_RuledApproximation_singular_tip_small
-- name    : OAI.RuledApproximation.singular_tip_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T07:11:58.691541+00:00
-- url     : https://prove2.me/theorems/89553403-3b24-47c2-8005-baccbe898949
-- title:
--   For $\gamma>1$, $(c^\gamma)^2=o(c^2)$ as $c\to0^+$
-- statement:
--   Let $\gamma>1$ be a real number. Then, as $c$ tends to $0$ through positive values,
--
--   $$
--   (c^\gamma)^2=o(c^2)\qquad(c\to0^+),
--   $$
--
--   that is, $(c^\gamma)^2/c^2\to0$ as $c\to0^+$.
--
--   In the singular part of the main covering theorem for the regular tetrahedron, the quantity expanded to order $c^2$ is $2\,\mathrm{cost}_{p,\gamma}(c)+8\sqrt2\,(c^\gamma)^2$, where the second term is the total cross-sectional area of the two triangular tip cylinders, whose size is proportional to $c^\gamma$. The lemma shows that this tip term does not contribute at order $c^2$ as long as $\gamma>1$.
--
--   **Formalization Note** The statement is `Asymptotics.IsLittleO (𝓝[>] 0) (fun c => (c^gamma)^2) (fun c => c^2)`, i.e. little-o along the filter of right neighbourhoods of $0$; $c^\gamma$ is the real power `Real.rpow` and the squares are natural-number powers.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/RuledCovering/SingularBounds.lean#L102-L116

import Mathlib
import Definitions.hex_15.hex_6b.Def_RuledCovering
import Definitions.hex_ec.hex_a2.Def_OAI_Geometry_RuledCovering_Projection
import Definitions.hex_fd.hex_6b.Def_OAI_Geometry_RuledCovering_Frames
import Definitions.hex_d9.hex_65.Def_OAI_Geometry_RuledCovering_OuterApproximation
import Definitions.hex_0e.hex_ca.Def_OAI_Geometry_RuledCovering_Lattice
import Definitions.hex_cc.hex_6d.Def_OAI_Geometry_RuledCovering_LocalApproximation
import Definitions.hex_7a.hex_b5.Def_OAI_Geometry_RuledCovering_HyperbolicLattice
import Definitions.hex_3d.hex_28.Def_OAI_Geometry_RuledCovering_HyperbolicCover
import Definitions.hex_f7.hex_04.Def_OAI_Geometry_RuledCovering_Isometries
import Definitions.hex_1a.hex_a2.Def_OAI_Geometry_RuledCovering_Hyperbolic
import Definitions.hex_33.hex_e9.Def_OAI_Geometry_RuledCovering_NilpotentLattice
import Definitions.hex_72.hex_47.Def_OAI_Geometry_RuledCovering_Nilpotent
import Definitions.hex_72.hex_cc.Def_OAI_Geometry_RuledCovering_SingularField

open OAI OAI.RuledApproximation
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

theorem OAI.RuledApproximation.singular_tip_small {gamma : ℝ} (hg : 1 < gamma) :
    Asymptotics.IsLittleO (𝓝[>] (0:ℝ)) (fun c : ℝ => (c^gamma)^2) (fun c => c^2) := by sorry
