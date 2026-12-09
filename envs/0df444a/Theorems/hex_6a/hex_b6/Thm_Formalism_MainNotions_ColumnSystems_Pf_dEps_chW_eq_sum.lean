-- Prove2me | Theorems.hex_6a.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_dEps_chW_eq_sum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.dEps_chW_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:00:31.794775+00:00
-- url     : https://prove2.me/theorems/6ab69e59-7861-58c5-bf94-fc9e51f11fcb
-- title:
--   Pf: d Eps ch W eq sum
-- statement:
--   The Pf construction uses the d Eps ch W eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondCongr.lean#L52-L58

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.dEps_chW_eq_sum (ez ey : Fin s → Fin r → ℕ) (ax : Fin r → ℕ) (i : Fin s) : dEps ez ey ax (chW i) = ∑ c, ez i c := by sorry
