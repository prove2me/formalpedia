-- Prove2me | Theorems.hex_5a.hex_91.Thm_Formalism_MainNotions_LemmaBAlt_low_prod
-- name    : Formalism.MainNotions.LemmaBAlt.low_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:32.815866+00:00
-- url     : https://prove2.me/theorems/5a9199d1-b373-5312-9682-9f6cacac0166
-- title:
--   Lemma BAlt: low prod
-- statement:
--   The Lemma BAlt construction uses the low prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L64-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L64-L79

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

theorem Formalism.MainNotions.LemmaBAlt.low_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (o : ι → ℕ)
    (hf : ∀ c ∈ s, ∀ m ∈ (f c).support, o c ≤ Finsupp.weight w m) :
    (∀ m ∈ (∏ c ∈ s, f c).support, ∑ c ∈ s, o c ≤ Finsupp.weight w m) ∧
    weightedHomogeneousComponent w (∑ c ∈ s, o c) (∏ c ∈ s, f c) =
      ∏ c ∈ s, weightedHomogeneousComponent w (o c) (f c) := by sorry
