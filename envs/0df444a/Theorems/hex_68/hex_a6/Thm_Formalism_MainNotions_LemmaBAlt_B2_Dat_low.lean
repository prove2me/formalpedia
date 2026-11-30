-- Prove2me | Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Dat.low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:41:46.834692+00:00
-- url     : https://prove2.me/theorems/68a68a7c-f4ec-4a3c-a9f2-e8ab7e9e1df1
-- title:
--   Dat: low
-- statement:
--   The Dat construction uses the low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L673-L682
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L673-L682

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
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
open Formalism.MainNotions.LemmaBAlt.B2.Dat
variable {N : ℕ} (d : Dat N r K σ R wv) (c : ℤ)

theorem Formalism.MainNotions.LemmaBAlt.B2.Dat.low (hNK : N ≤ K) (h0 : if 1 ≤ c then d.hs 0 = 0 else d.hs 0 = r + K) (J : Finset (Fin (r + K))) :
    Ord wv (d.o N) (d.Kf c N J) ∧
    weightedHomogeneousComponent wv (d.o N) (d.Kf c N J) = d.pl c N (Jp J) * d.tn c N (Jt J) := by sorry
