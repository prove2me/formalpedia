-- Prove2me | Theorems.hex_7f.hex_7d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_X_vec
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_X_vec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:32:59.161508+00:00
-- url     : https://prove2.me/theorems/7f7daafe-c71f-5253-bd84-d4391a315ad3
-- title:
--   Standard Monomial Space: s Degs X vec
-- statement:
--   The Standard Monomial Space construction uses the s Degs X vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L209-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L209-L218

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_X_vec {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n) (l : ι) (c : Fin n) (hl : l ∈ S)
    (hv : LL.vec l = true) : ∀ k ∈ sDegs LL S j (X (l, c) : MvPolynomial (ι × Fin n) R), k ∈ ({0, 1} : Set ℤ) := by sorry
