-- Prove2me | Theorems.hex_88.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_coord_clauses
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.coord_clauses
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:16:22.751289+00:00
-- url     : https://prove2.me/theorems/88843605-ad06-426b-a73e-e1636cdbe15f
-- title:
--   Standard Monomial Space: coord clauses
-- statement:
--   The Standard Monomial Space construction uses the coord clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L239-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L239-L252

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.coord_clauses {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι) (l : ι) (hl : l ∈ S) (c : Fin n) :
    (LL.vec l = true → (0 : WithTop ℤ) ≤ valS LL S (X (l, c) : MvPolynomial (ι × Fin n) R) ∧
          lam1S LL S (X (l, c) : MvPolynomial (ι × Fin n) R) ≤ (1 : WithBot ℤ)) ∧
    (LL.vec l = false → (-1 : WithTop ℤ) ≤ valS LL S (X (l, c) : MvPolynomial (ι × Fin n) R) ∧
          lam1S LL S (X (l, c) : MvPolynomial (ι × Fin n) R) ≤ (0 : WithBot ℤ)) := by sorry
