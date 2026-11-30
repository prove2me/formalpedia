-- Prove2me | Theorems.hex_9f.hex_24.Thm_Formalism_F_rank_eq_finrank_span
-- name    : Formalism.F.rank_eq_finrank_span
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:09:29.396341+00:00
-- url     : https://prove2.me/theorems/9f2487b3-8bc0-45e5-8aa7-1ca3b430d71f
-- title:
--   F: rank eq finrank span
-- statement:
--   The F construction uses the rank eq finrank span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/SaturationProperties.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/LatticeSlopesProofs/SaturationProperties.lean#L13-L35

import Definitions.hex_4d.hex_11.Def_Formalism_LatticeSlopes_Statement
import Definitions.hex_71.hex_26.Def_Formalism_LatticeSlopes_CovolAntiSameRank
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_9d.hex_49.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolEqGram
import Definitions.hex_90.hex_74.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopeInequality
import Definitions.hex_52.hex_c5.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SaturationProperties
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

theorem Formalism.F.rank_eq_finrank_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (N : Submodule ℤ E) [hN : DiscreteTopology N] :
    rk N = finrank ℝ (span ℝ (N : Set E)) := by sorry
