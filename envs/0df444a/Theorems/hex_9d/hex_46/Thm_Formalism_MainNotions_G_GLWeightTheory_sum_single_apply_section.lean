-- Prove2me | Theorems.hex_9d.hex_46.Thm_Formalism_MainNotions_G_GLWeightTheory_sum_single_apply_section
-- name    : Formalism.MainNotions.G.GLWeightTheory.sum_single_apply_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:45:38.851133+00:00
-- url     : https://prove2.me/theorems/9d46fddb-424c-4695-842a-903e15c7a91a
-- title:
--   GLWeight Theory: sum single apply section
-- statement:
--   The GLWeight Theory construction uses the sum single apply section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerPadicValuationBound.lean#L37-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DividedPowerPadicValuationBound.lean#L37-L56

import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Definitions.hex_13.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowerPadicValuationBound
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

theorem Formalism.MainNotions.G.GLWeightTheory.sum_single_apply_section {ι : Type} {n : ℕ} (g : ι → ι × Fin n) (hg : ∀ l, (g l).1 = l) (f : ι →₀ ℕ)
    (v : ι × Fin n) [Decidable (v = g v.1)] :
    (∑ l ∈ f.support, Finsupp.single (g l) (f l)) v = if v = g v.1 then f v.1 else 0 := by sorry
