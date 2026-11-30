-- Prove2me | Theorems.hex_7b.hex_74.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_twoP
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Std.twoP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:45.836281+00:00
-- url     : https://prove2.me/theorems/7b7490ea-d0e3-5e47-9c6d-ee4f631e0f99
-- title:
--   Std: two P
-- statement:
--   The Std construction uses the two P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PolyUpperBoundDelta.lean#L126-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PolyUpperBoundDelta.lean#L126-L142

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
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
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.Std.twoP (St : Std C0 Cde CE1 CE2 1 X) : 2 * (X.b' / X.p) ≤ eps X C0 * X.b' := by sorry
