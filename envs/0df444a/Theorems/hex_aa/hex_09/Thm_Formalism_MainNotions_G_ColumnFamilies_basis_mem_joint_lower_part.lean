-- Prove2me | Theorems.hex_aa.hex_09.Thm_Formalism_MainNotions_G_ColumnFamilies_basis_mem_joint_lower_part
-- name    : Formalism.MainNotions.G.ColumnFamilies.basis_mem_joint_lower_part
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:01:34.951974+00:00
-- url     : https://prove2.me/theorems/aa098074-9526-51b0-a364-53d878664779
-- title:
--   Column Families: basis mem joint lower part
-- statement:
--   The Column Families construction uses the basis mem joint lower part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L176-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L176-L182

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

theorem Formalism.MainNotions.G.ColumnFamilies.basis_mem_joint_lower_part (lam : ∀ i, Λ i) (x : X) (hx : ∀ i, J.P x i ∈ lowerLabels J lam i) : J.b x ∈ jointLowerPart J lam := by sorry
