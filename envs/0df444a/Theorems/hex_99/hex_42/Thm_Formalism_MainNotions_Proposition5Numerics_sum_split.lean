-- Prove2me | Theorems.hex_99.hex_42.Thm_Formalism_MainNotions_Proposition5Numerics_sum_split
-- name    : Formalism.MainNotions.Proposition5Numerics.sum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:40:58.340641+00:00
-- url     : https://prove2.me/theorems/99428019-0b12-5d5b-ac8d-a39298fd34d9
-- title:
--   Proposition5 Numerics: sum split
-- statement:
--   The Proposition5 Numerics construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L43-L47

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Theorems.hex_ee.hex_b2.Thm_Formalism_G0_DetDividesP_sum_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {T : Type} [Fintype T] {r K : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.sum_split {M : Type} [AddCommMonoid M] (f : T × Fin (r + K) → M) :
    ∑ v, f v = (∑ v : T × Fin r, f (v.1, Fin.castAdd K v.2)) + ∑ v : T × Fin K, f (v.1, Fin.natAdd r v.2) := by sorry
