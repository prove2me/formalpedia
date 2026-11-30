-- Prove2me | Theorems.hex_7e.hex_66.Thm_Formalism_MainNotions_G_ColumnFamilies_joint_lower_part_eq_span
-- name    : Formalism.MainNotions.G.ColumnFamilies.joint_lower_part_eq_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:30:27.92076+00:00
-- url     : https://prove2.me/theorems/7e66c3d6-6137-5bef-9440-4a0bdddf868c
-- title:
--   Column Families: joint lower part eq span
-- statement:
--   The Column Families construction uses the joint lower part eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L198-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L198-L212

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

theorem Formalism.MainNotions.G.ColumnFamilies.joint_lower_part_eq_span [Nonempty κ] (lam : ∀ i, Λ i) :
    jointLowerPart J lam = Submodule.span K (J.b '' {x | ∀ i, J.P x i ∈ lowerLabels J lam i}) := by sorry
