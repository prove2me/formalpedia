-- Prove2me | Theorems.hex_b6.hex_cc.Thm_Formalism_MainNotions_ThetaNormsAndLinks_hermFramePairNormalForm_frameSpan_le_of_generators
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.hermFramePairNormalForm_frameSpan_le_of_generators
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:59.931318+00:00
-- url     : https://prove2.me/theorems/b6ccbdfe-bd5a-59ae-80c2-4e4e9a8cd3b3
-- title:
--   Theta Norms And Links: herm Frame Pair Normal Form frame Span le of generators
-- statement:
--   The Theta Norms And Links construction uses the herm Frame Pair Normal Form frame Span le of generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L592-L597
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L592-L597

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

theorem Formalism.MainNotions.ThetaNormsAndLinks.hermFramePairNormalForm_frameSpan_le_of_generators (D : D7) (i : D.ntw.Tw) (j : ℕ) (b : Bool) : IntegralHeckeForms.V0 D.nexp i j b ≤ IntegralHeckeForms.Fm0 D.nexp i j b := by sorry
