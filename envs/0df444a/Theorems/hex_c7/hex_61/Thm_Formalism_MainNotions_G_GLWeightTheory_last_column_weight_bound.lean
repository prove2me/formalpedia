-- Prove2me | Theorems.hex_c7.hex_61.Thm_Formalism_MainNotions_G_GLWeightTheory_last_column_weight_bound
-- name    : Formalism.MainNotions.G.GLWeightTheory.last_column_weight_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:51.166899+00:00
-- url     : https://prove2.me/theorems/c761ac9b-33fd-518b-9aed-595451bb1ea9
-- title:
--   GLWeight Theory: last column weight bound
-- statement:
--   The GLWeight Theory construction uses the last column weight bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L138-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L138-L171

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.last_column_weight_bound {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι) (A : Fin r → ι)
    (d : ι → ℕ) (m : ι × Fin r →₀ ℕ) (hm : ∀ i, multideg m i = d i)
    (h0 : ∀ l, l ≠ lastIdx r → m (A l, lastIdx r) = 0) :
    eWt LL S m ≤ (m (A (lastIdx r), lastIdx r) : ℤ) + (degOther LL S A d : ℤ) := by sorry
