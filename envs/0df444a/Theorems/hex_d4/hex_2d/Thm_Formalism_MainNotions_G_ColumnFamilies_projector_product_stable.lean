-- Prove2me | Theorems.hex_d4.hex_2d.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_stable
-- name    : Formalism.MainNotions.G.ColumnFamilies.projector_product_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:04:15.295952+00:00
-- url     : https://prove2.me/theorems/d42d6eea-3b9e-5aff-a85c-bc70b330da66
-- title:
--   Column Families: projector product stable
-- statement:
--   The Column Families construction uses the projector product stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L109-L115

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

theorem Formalism.MainNotions.G.ColumnFamilies.projector_product_stable (lam : ∀ i, Λ i) (l : List κ) (S : Submodule K V) (hS : ∀ i a, ∀ x ∈ S, J.e i a x ∈ S) (x : V)
    (hx : x ∈ S) : projectorProduct J lam l x ∈ S := by sorry
