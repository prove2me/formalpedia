-- Prove2me | Theorems.hex_8a.hex_a6.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_kill
-- name    : Formalism.MainNotions.G.ColumnFamilies.projector_product_kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:30:16.382631+00:00
-- url     : https://prove2.me/theorems/8aa692f3-54de-51c5-804a-587c5fc28690
-- title:
--   Column Families: projector product kill
-- statement:
--   The Column Families construction uses the projector product kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L89-L97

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

theorem Formalism.MainNotions.G.ColumnFamilies.projector_product_kill (lam : ∀ i, Λ i) (l : List κ) (j : κ) (hj : j ∈ l) (y : V) (hy : J.e j (lam j) y = 0) :
    projectorProduct J lam l y = 0 := by sorry
