-- Prove2me | Theorems.hex_7e.hex_e4.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_div_le_rpow
-- name    : Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.div_le_rpow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:43:28.103302+00:00
-- url     : https://prove2.me/theorems/7ee47153-26e0-48ee-819b-ec256460df16
-- title:
--   Galois Irreducibility: div le rpow
-- statement:
--   The Galois Irreducibility construction uses the div le rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/IRRExcludedCount.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/IRRExcludedCount.lean#L47-L64

import Definitions.hex_1b.hex_51.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRBBCard
import Definitions.hex_d1.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRBBDivides
import Definitions.hex_8e.hex_0d.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRExcludedCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility

theorem Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.div_le_rpow (Y M : ℝ) (hY : 1 ≤ Y) (hM : 0 < M) (h : Y < M ^ 4) :
    Y / M ≤ Y ^ ((3 : ℝ) / 4) := by sorry
