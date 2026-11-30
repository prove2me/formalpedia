-- Prove2me | Theorems.hex_af.hex_62.Thm_Formalism_MainNotions_G_ColumnFamilies_projector_product_cons
-- name    : Formalism.MainNotions.G.ColumnFamilies.projector_product_cons
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:58:54.779967+00:00
-- url     : https://prove2.me/theorems/af621f0b-38f7-5f30-a6ae-a0d7b90c91d7
-- title:
--   Column Families: projector product cons
-- statement:
--   The Column Families construction uses the projector product cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L71-L72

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

theorem Formalism.MainNotions.G.ColumnFamilies.projector_product_cons (lam : ∀ i, Λ i) (i : κ) (l : List κ) (x : V) :
    projectorProduct J lam (i :: l) x = J.e i (lam i) (projectorProduct J lam l x) := by sorry
