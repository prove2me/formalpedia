-- Prove2me | Theorems.hex_9b.hex_02.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_dimensions_flattened_weights
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_dimensions_flattened_weights
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:03:28.854664+00:00
-- url     : https://prove2.me/theorems/9b023e59-ac71-59a1-898f-7a2ccedb9cc5
-- title:
--   Pf: sum dimensions flattened weights
-- statement:
--   The Pf construction uses the sum dimensions flattened weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L88-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L88-L104

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.sum_dimensions_flattened_weights (hD : RestDims) {p n' : ℕ} (R : RS p n') (m : ℕ) (hm : 1 ≤ m) (TT : Finset (Fin n'))
    (A B : TT → ℕ) :
    ∑ j ∈ Fintype.piFinset (fun s : TT => Finset.range (min (A s) (B s) + 1)),
        dL R (flatW m (fun s => A s - j s) (fun s => B s - j s)) =
      (dimHH (m := m) R.Kf TT (ex A) (ex B) : ℝ) / gaussianNumber (p ^ n') (m + 1) := by sorry
