-- Prove2me | Theorems.hex_ca.hex_b3.Thm_Formalism_MainNotions_G_ColumnFamilies_strict_joint_lower_le
-- name    : Formalism.MainNotions.G.ColumnFamilies.strict_joint_lower_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:59.074628+00:00
-- url     : https://prove2.me/theorems/cab3baf0-ce65-47c9-a665-f0464ff12d0e
-- title:
--   Column Families: strict joint lower le
-- statement:
--   The Column Families construction uses the strict joint lower le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L140-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L140-L140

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

theorem Formalism.MainNotions.G.ColumnFamilies.strict_joint_lower_le (lam : ∀ i, Λ i) : strictJointLower J lam ≤ jointLowerPart J lam := by sorry
