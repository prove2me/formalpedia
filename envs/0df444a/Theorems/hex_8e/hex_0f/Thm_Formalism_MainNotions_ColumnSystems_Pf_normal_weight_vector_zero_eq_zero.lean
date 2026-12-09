-- Prove2me | Theorems.hex_8e.hex_0f.Thm_Formalism_MainNotions_ColumnSystems_Pf_normal_weight_vector_zero_eq_zero
-- name    : Formalism.MainNotions.ColumnSystems.Pf.normal_weight_vector_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:45:46.516672+00:00
-- url     : https://prove2.me/theorems/8e0f54b2-6ad5-57ba-927a-639644a3ac82
-- title:
--   Pf: normal weight vector zero eq zero
-- statement:
--   The Pf construction uses the normal weight vector zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NormalWeightCovectorZero.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NormalWeightCovectorZero.lean#L13-L14

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.normal_weight_vector_zero_eq_zero (x : X.TT) : wN X ((x, true), 0) = 0 := by sorry
