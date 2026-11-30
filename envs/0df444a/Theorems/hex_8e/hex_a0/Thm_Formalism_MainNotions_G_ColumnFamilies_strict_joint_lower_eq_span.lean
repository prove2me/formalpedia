-- Prove2me | Theorems.hex_8e.hex_a0.Thm_Formalism_MainNotions_G_ColumnFamilies_strict_joint_lower_eq_span
-- name    : Formalism.MainNotions.G.ColumnFamilies.strict_joint_lower_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:30:03.557625+00:00
-- url     : https://prove2.me/theorems/8ea041b5-7511-54c0-88df-0acab9f6293f
-- title:
--   Column Families: strict joint lower eq span
-- statement:
--   The Column Families construction uses the strict joint lower eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L214-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L214-L251

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)

theorem Formalism.MainNotions.G.ColumnFamilies.strict_joint_lower_eq_span [Nonempty κ] (lam : ∀ i, Λ i) :
    strictJointLower J lam = Submodule.span K (J.b '' {x | (∀ i, J.P x i ∈ lowerLabels J lam i) ∧ J.P x ≠ lam}) := by sorry
