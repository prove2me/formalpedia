-- Prove2me | Theorems.hex_bb.hex_d3.Thm_Formalism_MainNotions_S_Pv_HH_one_le_prod_max
-- name    : Formalism.MainNotions.S.Pv.HH.one_le_prod_max
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:40:13.201137+00:00
-- url     : https://prove2.me/theorems/bbd359fc-3de8-5dfe-bce2-d85b75db0640
-- title:
--   HH: one le prod max
-- statement:
--   The HH construction uses the one le prod max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/OneLeProdMax.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/OneLeProdMax.lean#L14-L17

import Definitions.hex_fc.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadingMinorEmbeddingBound
import Definitions.hex_6a.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_OneLeProdMax
import Theorems.hex_93.hex_6f.Thm_Formalism_MainNotions_GramProductBounds_one_le_prod_max

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.S.Pv.HH.one_le_prod_max {ι : Type*} (s : Finset ι) (g : ι → ℝ) : 1 ≤ ∏ i ∈ s, max 1 (g i) := by sorry
