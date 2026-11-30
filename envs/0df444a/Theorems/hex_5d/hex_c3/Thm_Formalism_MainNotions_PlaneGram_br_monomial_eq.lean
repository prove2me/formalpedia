-- Prove2me | Theorems.hex_5d.hex_c3.Thm_Formalism_MainNotions_PlaneGram_br_monomial_eq
-- name    : Formalism.MainNotions.PlaneGram.br_monomial_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:02.06762+00:00
-- url     : https://prove2.me/theorems/5dc35092-ebb4-5751-a3e0-98316e12c7cc
-- title:
--   Plane Gram: br monomial eq
-- statement:
--   The Plane Gram construction uses the br monomial eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L15-L17

import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.MainNotions.PlaneGram.br_monomial_eq (s : Fin r →₀ ℕ) (c : K) :
    (monomial s c : MvPolynomial (Fin r) K) = C c * ∏ a, X a ^ s a := by sorry
