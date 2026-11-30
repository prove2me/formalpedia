-- Prove2me | Theorems.hex_66.hex_6d.Thm_Formalism_MainNotions_LemmaBAlt_B2_kcol_low
-- name    : Formalism.MainNotions.LemmaBAlt.B2.kcol_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:18:30.883575+00:00
-- url     : https://prove2.me/theorems/666d5072-8e3c-4a9b-8ddd-39e82e2891cb
-- title:
--   B2: kcol low
-- statement:
--   The B2 construction uses the kcol low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L850-L901
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L850-L901

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable (R : Type*) [CommRing R] {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.kcol_low (LL : Letters (Fin N)) (B : Fin N → ℕ) (om : Fin N → ℕ) (hNK : N + r ≤ K) (hom : StrictAnti om)
    (hpos : ∀ i, 0 < om i) (P : PPath (r + K) N LL B) (c : ℤ) (J : Finset (Fin (r + K))) :
    (∀ m ∈ (Kcol R P.mu c N J).support, oc om P.mu c ≤ monWt LL om m) ∧
    weightedHomogeneousComponent (symWt (r := r) (K := K) LL om) (oc om P.mu c) (Kcol R P.mu c N J) =
      plTanCol R P.mu c J := by sorry
