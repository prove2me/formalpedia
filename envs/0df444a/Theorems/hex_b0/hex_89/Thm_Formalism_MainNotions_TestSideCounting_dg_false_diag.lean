-- Prove2me | Theorems.hex_b0.hex_89.Thm_Formalism_MainNotions_TestSideCounting_dg_false_diag
-- name    : Formalism.MainNotions.TestSideCounting.dg_false_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:53.504681+00:00
-- url     : https://prove2.me/theorems/b089bac9-51df-58e5-8c80-01acc9ab4ab9
-- title:
--   Test Side Counting: dg false diag
-- statement:
--   The Test Side Counting construction uses the dg false diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L84-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L84-L111

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Theorems.hex_c0.hex_df.Thm_Formalism_L2_G_Model_Nv_false_eq
import Theorems.hex_ed.hex_e4.Thm_Formalism_L2_G_Model_Nv_true_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder

theorem Formalism.MainNotions.TestSideCounting.dg_false_diag (m : ℕ) (c t : Fin (m + 1)) (ht : t.val < m) :
    dg m false c (t, t) = if t < c then 1 else 0 := by sorry
