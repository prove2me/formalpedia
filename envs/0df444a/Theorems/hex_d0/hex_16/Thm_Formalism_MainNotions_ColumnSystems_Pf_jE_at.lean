-- Prove2me | Theorems.hex_d0.hex_16.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_at
-- name    : Formalism.MainNotions.ColumnSystems.Pf.jE_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:23:24.474314+00:00
-- url     : https://prove2.me/theorems/d0164b43-a95d-55ef-a030-c2e26b5a534d
-- title:
--   Pf: j E at
-- statement:
--   The Pf construction uses the j E at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L189-L197

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.jE_at (S : SegData s) (jl : Fin S.t → ℕ) (l : Fin S.t) : jE S jl (S.sigma + l.val) = jl l := by sorry
