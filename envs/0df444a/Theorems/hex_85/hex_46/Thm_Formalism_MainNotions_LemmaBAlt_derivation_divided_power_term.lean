-- Prove2me | Theorems.hex_85.hex_46.Thm_Formalism_MainNotions_LemmaBAlt_derivation_divided_power_term
-- name    : Formalism.MainNotions.LemmaBAlt.derivation_divided_power_term
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:19.567826+00:00
-- url     : https://prove2.me/theorems/85467c07-ce35-5851-b6d8-20e812cd1e87
-- title:
--   Lemma BAlt: derivation divided power term
-- statement:
--   The Lemma BAlt construction uses the derivation divided power term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L155-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L155-L198

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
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
variable {R : Type*} [CommRing R] {σ ι : Type*} [DecidableEq ι]

theorem Formalism.MainNotions.LemmaBAlt.derivation_divided_power_term (sg : ι → R) (src dst : ι → σ) (hs : Function.Injective src) (hd : ∀ l l', dst l' ≠ src l)
    (s : Finset ι) (m : σ →₀ ℕ) (f : ι →₀ ℕ) (l : ι) (hl : l ∈ s) :
    dividedPowerDerivation sg src dst l (dividedPowerTerm sg src dst s m f) =
      (f l + 1) • dividedPowerTerm sg src dst s m (f + Finsupp.single l 1) := by sorry
