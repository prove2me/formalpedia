-- Prove2me | Theorems.hex_53.hex_39.Thm_Formalism_MainNotions_LemmaBAlt_weight_of_canonical_Psi_support
-- name    : Formalism.MainNotions.LemmaBAlt.weight_of_canonical_Psi_support
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:16.529146+00:00
-- url     : https://prove2.me/theorems/533972d7-08aa-594d-985f-e2e1ded713f2
-- title:
--   Lemma BAlt: weight of canonical Psi support
-- statement:
--   The Lemma BAlt construction uses the weight of canonical Psi support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L898-L916
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L898-L916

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
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.weight_of_canonical_Psi_support {B : Fin N → ℕ} (Pa : PPath n N LL B) (R : Type*) [CommRing R]
    (m : Fin N × Fin n →₀ ℕ) (hm : m ∈ (Psi R Pa.mu (Ican Pa.mu)).support) : wtS LL Set.univ m = pEnd Pa.mu := by sorry
