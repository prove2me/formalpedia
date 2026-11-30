-- Prove2me | Theorems.hex_bd.hex_05.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_subset
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_subset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:41:36.2414+00:00
-- url     : https://prove2.me/theorems/bd054c85-8fa8-4f9f-8c25-23ac8647468b
-- title:
--   Standard Monomial Space: s Degs subset
-- statement:
--   The Standard Monomial Space construction uses the s Degs subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L201-L207

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_subset {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n) (G : MvPolynomial (ι × Fin n) R)
    (s : Set ℤ) (h : ∀ m, SuppIn s ((twistSub LL S j G).coeff m)) : ∀ k ∈ sDegs LL S j G, k ∈ s := by sorry
