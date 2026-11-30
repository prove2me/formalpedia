-- Prove2me | Theorems.hex_59.hex_21.Thm_Formalism_MainNotions_G_ColumnFamilies_strict_lower_part_eq_span
-- name    : Formalism.MainNotions.G.ColumnFamilies.strict_lower_part_eq_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:35:01.262496+00:00
-- url     : https://prove2.me/theorems/59215a1f-6796-54ef-afcd-84b9e433676f
-- title:
--   Column Families: strict lower part eq span
-- statement:
--   The Column Families construction uses the strict lower part eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L124-L127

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

theorem Formalism.MainNotions.G.ColumnFamilies.strict_lower_part_eq_span (lam : ∀ i, Λ i) (i : κ) :
    J.Pl ⊓ componentSum J i (strictLowerLabels J lam i) = Submodule.span K (J.b '' {x | J.P x i ∈ strictLowerLabels J lam i}) := by sorry
