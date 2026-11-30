-- Prove2me | Theorems.hex_83.hex_aa.Thm_Formalism_MainNotions_ColumnSystems_Pf_pcEnc_abs
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pcEnc_abs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:30.020417+00:00
-- url     : https://prove2.me/theorems/83aa426f-fa7e-5c95-8065-41e903dc4b1e
-- title:
--   Pf: pc Enc abs
-- statement:
--   The Pf construction uses the pc Enc abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L148-L153

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.pcEnc_abs {K s : ℕ} {v : Fin K → ℤ} {T : ℤ} (hT : 0 ≤ T) (hv : ∀ i, |v i| ≤ T) (q : Fin (2 * s + 1)) :
    pcEnc K s v q ∈ Finset.Icc (-T) T := by sorry
