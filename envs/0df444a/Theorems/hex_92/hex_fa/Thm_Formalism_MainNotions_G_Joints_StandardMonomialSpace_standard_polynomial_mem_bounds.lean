-- Prove2me | Theorems.hex_92.hex_fa.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_standard_polynomial_mem_bounds
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.standard_polynomial_mem_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:40:06.237711+00:00
-- url     : https://prove2.me/theorems/92fa7fc7-990e-4bb4-bfd6-f194371226b1
-- title:
--   Standard Monomial Space: standard polynomial mem bounds
-- statement:
--   The Standard Monomial Space construction uses the standard polynomial mem bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L848-L872
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L848-L872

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
open Formalism.MainNotions.CovariantDegrees
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.standard_polynomial_mem_bounds {N n : ℕ} [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ)
    (hA3 : ∀ th M : Fin N → ℤ, A3at R N n LL B th M) (P : PPath n N LL B) (I : ℤ → Finset (Fin n))
    (hI : IsSt P.mu I) :
    Psi R P.mu I ∈ Pol R n B ∧ ∀ i : Fin (N + 1),
      ((P.mu i (lastIdx n) : ℤ) : WithTop ℤ) ≤ valS LL (pre i) (Psi R P.mu I) ∧
      lam1S LL (pre i) (Psi R P.mu I) ≤ ((P.mu i 0 : ℤ) : WithBot ℤ) := by sorry
