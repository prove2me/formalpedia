-- Prove2me | Theorems.hex_ba.hex_fa.Thm_CoverDenseAlt_idx_sup
-- name    : CoverDenseAlt.idx_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:46.860134+00:00
-- url     : https://prove2.me/theorems/bafab623-1793-5f9d-afc5-d9800ffcdf2f
-- title:
--   Cover Dense Alt: idx sup
-- statement:
--   The Cover Dense Alt construction uses the idx sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L21-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L21-L57

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

theorem CoverDenseAlt.idx_sup {N F G : Submodule R M} (h : N ≤ F) (hd : Disjoint F G) :
    idx (N ⊔ G) (F ⊔ G) = idx N F := by sorry
