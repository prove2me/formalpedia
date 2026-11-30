-- Prove2me | Theorems.hex_a7.hex_b2.Thm_Formalism_MainNotions_TestSideCounting_fam_deg
-- name    : Formalism.MainNotions.TestSideCounting.fam_deg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:38.312213+00:00
-- url     : https://prove2.me/theorems/a7b22d7e-1c7e-5430-b167-ff07a7eb9bf6
-- title:
--   Test Side Counting: fam deg
-- statement:
--   The Test Side Counting construction uses the fam deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L50-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L50-L82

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

theorem Formalism.MainNotions.TestSideCounting.fam_deg (F : Type) [Field F] (m : ℕ) (vec : Bool) (α : Fin (m + 1) →₀ ℕ)
    (g : MvPolynomial (Fin (m + 1) × Fin (m + 1)) F) (e : Fin (m + 1) × Fin (m + 1) →₀ ℕ)
    (hg : (colLex (m + 1) (m + 1)).degree g = e ∧ (colLex (m + 1) (m + 1)).leadingCoeff g = 1) :
    (colLex (m + 1) (m + 1)).degree ((∏ c, Mv F m vec c ^ α c) * g) = (∑ c, α c • dg m vec c) + e ∧
      (colLex (m + 1) (m + 1)).leadingCoeff ((∏ c, Mv F m vec c ^ α c) * g) = 1 := by sorry
