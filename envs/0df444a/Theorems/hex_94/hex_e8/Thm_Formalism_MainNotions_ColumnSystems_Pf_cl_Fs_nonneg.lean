-- Prove2me | Theorems.hex_94.hex_e8.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_Fs_nonneg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cl_Fs_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:48.176571+00:00
-- url     : https://prove2.me/theorems/94e8a4db-ef9a-5363-90c9-80a717d32368
-- title:
--   Pf: cl Fs nonneg
-- statement:
--   The Pf construction uses the cl Fs nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L521-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L521-L529

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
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
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.cl_Fs_nonneg (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT)) (m : ℝ)
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) (z : FinalTheorems (segS X.TT j) X.m (X.seg C0 CE1 CE2 j).t) :
    0 ≤ Fs C0 CE1 CE2 X j m rz ry z := by sorry
