-- Prove2me | Theorems.hex_66.hex_38.Thm_Formalism_MainNotions_LemmaBAlt_low_mul
-- name    : Formalism.MainNotions.LemmaBAlt.low_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:22:10.076134+00:00
-- url     : https://prove2.me/theorems/66380dfb-0dd6-4933-9d03-0d87963fa81a
-- title:
--   Lemma BAlt: low mul
-- statement:
--   The Lemma BAlt construction uses the low mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L14-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L14-L62

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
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
variable {R σ : Type*} [CommRing R] (w : σ → ℕ)

theorem Formalism.MainNotions.LemmaBAlt.low_mul {f g : MvPolynomial σ R} {a b : ℕ} (hf : ∀ m ∈ f.support, a ≤ Finsupp.weight w m)
    (hg : ∀ m ∈ g.support, b ≤ Finsupp.weight w m) :
    (∀ m ∈ (f * g).support, a + b ≤ Finsupp.weight w m) ∧
    weightedHomogeneousComponent w (a + b) (f * g) =
      weightedHomogeneousComponent w a f * weightedHomogeneousComponent w b g := by sorry
