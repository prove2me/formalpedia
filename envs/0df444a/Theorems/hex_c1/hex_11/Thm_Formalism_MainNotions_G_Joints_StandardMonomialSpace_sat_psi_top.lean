-- Prove2me | Theorems.hex_c1.hex_11.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sat_psi_top
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_psi_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:17.720227+00:00
-- url     : https://prove2.me/theorems/c111cabd-bead-5554-8677-b6ec06c4eaf2
-- title:
--   Standard Monomial Space: sat psi top
-- statement:
--   The Standard Monomial Space construction uses the sat psi top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1504-L1528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1504-L1528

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
open Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_psi_top (O : Type) [CommRing O]
    (N n : ℕ) (LL : Letters (Fin N))
    (hA2 : ∀ B : Fin N → ℕ,
      Submodule.span O {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi O P.mu I} =
        Pol O n B) :
    Submodule.span O {G : MvPolynomial (Fin N × Fin n) O | ∃ (B : Fin N → ℕ) (P : PPath n N LL B)
      (I : ℤ → Finset (Fin n)), IsSt P.mu I ∧ G = Psi O P.mu I} = ⊤ := by sorry
