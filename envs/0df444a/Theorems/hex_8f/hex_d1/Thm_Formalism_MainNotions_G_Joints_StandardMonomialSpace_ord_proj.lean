-- Prove2me | Theorems.hex_8f.hex_d1.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_ord_proj
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.ord_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:01.923501+00:00
-- url     : https://prove2.me/theorems/8fd12198-481d-57f5-9cc0-42cb956627a2
-- title:
--   Standard Monomial Space: ord proj
-- statement:
--   The Standard Monomial Space construction uses the ord proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1095-L1149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1095-L1149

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.ord_proj [NeZero r] {K : ℕ} [NeZero K] (R : Type) [CommRing R]
    (hPol : ∀ (n : ℕ) [NeZero n] (b : Fin (segN F j) → ℕ) (P : PPath n (segN F j) (segLL F j) b)
      (I : ℤ → Finset (Fin n)), IsSt P.mu I → Psi R P.mu I ∈ Pol R n b)
    (m : ℤ → ℤ) (th o : ℤ → ℝ) (x : SegRing R r K)
    (hx : x ∈ Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs0 F j K m th)))
    (hx2 : x ∈ restrictSupport R (ordSet F j K o)) :
    x ∈ Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs F j K m th o)) := by sorry
