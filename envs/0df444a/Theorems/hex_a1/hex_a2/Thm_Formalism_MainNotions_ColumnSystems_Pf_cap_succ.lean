-- Prove2me | Theorems.hex_a1.hex_a2.Thm_Formalism_MainNotions_ColumnSystems_Pf_cap_succ
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cap_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:15:51.777765+00:00
-- url     : https://prove2.me/theorems/a1a24067-eb77-59e6-b301-ee56d1d05abf
-- title:
--   Pf: cap succ
-- statement:
--   The Pf construction uses the cap succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L134-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L134-L150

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

theorem Formalism.MainNotions.ColumnSystems.Pf.cap_succ (p : ℕ) (S : SegData s) (b : SegBlock s r) (i : Fin s) :
    cap p S b (i.val + 1) = cap p S b i.val + ((coarseA p S b i : ℤ) - (oEff S b i : ℤ)) := by sorry
