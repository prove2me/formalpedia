-- Prove2me | Theorems.hex_52.hex_37.Thm_Formalism_F_slope_le_max_maxSlope
-- name    : Formalism.F.slope_le_max_maxSlope
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:37:07.584801+00:00
-- url     : https://prove2.me/theorems/5237c0e2-6c58-4fa8-9641-7c0f7f621814
-- title:
--   F: slope le max max Slope
-- statement:
--   The F construction uses the slope le max max Slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/OrthSum.lean#L104-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/OrthSum.lean#L104-L193

import Definitions.hex_4d.hex_11.Def_Formalism_LatticeSlopes_Statement
import Definitions.hex_71.hex_26.Def_Formalism_LatticeSlopes_CovolAntiSameRank
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_9d.hex_49.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolEqGram
import Definitions.hex_1a.hex_f7.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolPos
import Definitions.hex_f4.hex_2d.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DegQuot
import Definitions.hex_4d.hex_cf.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_GramDetLe
import Definitions.hex_f6.hex_ca.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopesBdd
import Definitions.hex_84.hex_4a.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopeLeMuMaxOf
import Definitions.hex_90.hex_74.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopeInequality
import Definitions.hex_38.hex_a0.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_OrthSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.F
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000

theorem Formalism.F.slope_le_max_maxSlope (L₁ L₂ : Submodule ℤ E) (h1 : DiscreteTopology L₁)
    (h2 : DiscreteTopology L₂) (h : ∀ x ∈ L₁, ∀ y ∈ L₂, inner ℝ x y = 0)
    (hd : DiscreteTopology (L₁ ⊔ L₂ : Submodule ℤ E))
    (N : Submodule ℤ E) (hN : N ≤ L₁ ⊔ L₂) (hN0 : N ≠ ⊥) :
    slope N ≤ max (muMax L₁) (muMax L₂) := by sorry
