-- Prove2me | Theorems.hex_71.hex_02.Thm_Formalism_MainNotions_TestSideCounting_key_inj
-- name    : Formalism.MainNotions.TestSideCounting.key_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:38.335989+00:00
-- url     : https://prove2.me/theorems/710260de-3db1-5cce-bf59-a2d5df492ca7
-- title:
--   Test Side Counting: key inj
-- statement:
--   The Test Side Counting construction uses the key inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L168-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L168-L236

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

theorem Formalism.MainNotions.TestSideCounting.key_inj (m : ℕ) (top vec : Bool) (d : ℕ) (ν : Fin (m + 1) → ℕ) (htop : top = false → d = 0)
    (α α' : Fin (m + 1) →₀ ℕ) (hα : ∑ c, α c = d) (hα' : ∑ c, α' c = d) (x x' : Xs m top vec ν)
    (h : (∑ c, α c • dg m vec c) + x.1 = (∑ c, α' c • dg m vec c) + x'.1) : α = α' := by sorry
