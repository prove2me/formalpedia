-- Prove2me | Theorems.hex_6f.hex_a9.Thm_Formalism_MainNotions_G_ColumnFamilies_sub_projector_product_mem_strict
-- name    : Formalism.MainNotions.G.ColumnFamilies.sub_projector_product_mem_strict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:36:39.567274+00:00
-- url     : https://prove2.me/theorems/6fa91e52-695f-56a7-ad8d-9fe92c2ca011
-- title:
--   Column Families: sub projector product mem strict
-- statement:
--   The Column Families construction uses the sub projector product mem strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L162-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L162-L174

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

theorem Formalism.MainNotions.G.ColumnFamilies.sub_projector_product_mem_strict (lam : ∀ i, Λ i) (l : List κ) (x : V) (hx : x ∈ jointLowerPart J lam) :
    x - projectorProduct J lam l x ∈ strictJointLower J lam := by sorry
