-- Prove2me | Theorems.hex_a7.hex_63.Thm_Formalism_MainNotions_LemmaBAlt_twist_substitution_outside
-- name    : Formalism.MainNotions.LemmaBAlt.twist_substitution_outside
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:35.018138+00:00
-- url     : https://prove2.me/theorems/a763ba36-0504-53b0-8109-80b4a3c96874
-- title:
--   Lemma BAlt: twist substitution outside
-- statement:
--   The Lemma BAlt construction uses the twist substitution outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L604-L605
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L604-L605

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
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
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)

theorem Formalism.MainNotions.LemmaBAlt.twist_substitution_outside {l : Fin N} (hl : l ∉ S) (m : Fin n) : twistSub (R := ℤ) LL S jj (X (l, m)) = X (l, m) := by sorry
