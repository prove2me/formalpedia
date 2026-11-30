-- Prove2me | Theorems.hex_69.hex_86.Thm_Formalism_MainNotions_ThetaNormsAndLinks_QPack_htb_at
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.QPack.htb_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:49:46.10698+00:00
-- url     : https://prove2.me/theorems/6986413d-dbd2-5817-9f8d-ac91e7a1ce4a
-- title:
--   QPack: htb at
-- statement:
--   The QPack construction uses the htb at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L414-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L414-L461

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM

theorem Formalism.MainNotions.ThetaNormsAndLinks.QPack.htb_at {D : D7} {r j p : ℕ} {Lc : ModuliIntegralCharts.Loc D r j p} {y : Lc.Pt Lc.Xm} (Q : QPack Lc y) :
    ModuliIntegralCharts.Ospan (C := (Lc.fld y).C) (Set.range (Lc.ht y)) ≤ Lc.om y ∧
    ∀ x ∈ Lc.om y, ∀ c : (Lc.fld y).C, ‖c‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) →
      c • x ∈ ModuliIntegralCharts.Ospan (C := (Lc.fld y).C) (Set.range (Lc.ht y)) := by sorry
