-- Prove2me | Theorems.hex_4d.hex_be.Thm_Formalism_F_finite_mem_norm_le
-- name    : Formalism.F.finite_mem_norm_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:36:29.125371+00:00
-- url     : https://prove2.me/theorems/4dbe3ab8-bf33-4053-b8e8-360f2df1435b
-- title:
--   F: finite mem norm le
-- statement:
--   The F construction uses the finite mem norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/FiniteSaturated.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/FiniteSaturated.lean#L20-L28

import Definitions.hex_4d.hex_11.Def_Formalism_LatticeSlopes_Statement
import Definitions.hex_71.hex_26.Def_Formalism_LatticeSlopes_CovolAntiSameRank
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_1a.hex_f7.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolPos
import Definitions.hex_f4.hex_2d.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DegQuot
import Definitions.hex_52.hex_c5.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SaturationProperties
import Definitions.hex_ea.hex_9e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_MuMaxAttained
import Definitions.hex_9a.hex_77.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_FiniteSaturated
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
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem Formalism.F.finite_mem_norm_le (L : Submodule ℤ E) [hL : DiscreteTopology L] (C : ℝ) :
    {v : E | v ∈ L ∧ ‖v‖ ≤ C}.Finite := by sorry
