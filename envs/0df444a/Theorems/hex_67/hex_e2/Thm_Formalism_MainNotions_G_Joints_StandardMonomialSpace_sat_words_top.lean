-- Prove2me | Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sat_words_top
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_words_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:19.788698+00:00
-- url     : https://prove2.me/theorems/67e27e73-c2a7-4d66-99d4-eab556b14044
-- title:
--   Standard Monomial Space: sat words top
-- statement:
--   The Standard Monomial Space construction uses the sat words top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1561-L1600
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1561-L1600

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_words_top (O : Type) [CommRing O] (N r K : ℕ) (LL : Letters (Fin N))
    (hr : ∀ B : Fin N → ℕ,
      Submodule.span O {G | ∃ P : PPath r N LL B, ∃ I : ℤ → Finset (Fin r), IsSt P.mu I ∧ G = Psi O P.mu I} =
        Pol O r B)
    (hK : ∀ B : Fin N → ℕ,
      Submodule.span O {G | ∃ P : PPath K N LL B, ∃ I : ℤ → Finset (Fin K), IsSt P.mu I ∧ G = Psi O P.mu I} =
        Pol O K B) :
    Formalism.MainNotions.CovariantDegrees.XXZ O {q : (Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ) |
      ∃ b' b'' : Fin N → ℕ, (∃ P1 : PPath r N LL b', P1.mu = q.1) ∧ ∃ P2 : PPath K N LL b'', P2.mu = q.2} = ⊤ := by sorry
