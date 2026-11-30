-- Prove2me | Theorems.hex_7a.hex_98.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_kF_mul_prod_le_kx
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_kF_mul_prod_le_kx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:03:30.072112+00:00
-- url     : https://prove2.me/theorems/7a983df1-48f3-50d9-9938-3ab31f24b667
-- title:
--   Pf: sum k F mul prod le kx
-- statement:
--   The Pf construction uses the sum k F mul prod le kx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L47-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L47-L78

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.sum_kF_mul_prod_le_kx (hD : RestDims) (K : Cst) (X : Dat) (hm : 1 ≤ X.m) (R : RS X.p X.n') (hK : KeyIneq K X R)
    (A : X.TT → ℕ) (hA : A ∈ Fintype.piFinset (fun _ : X.TT => X.WaP K))
    (B : X.TT → ℕ) (hB : B ∈ Fintype.piFinset (fun _ : X.TT => X.WbP K)) :
    ∑ j ∈ Fintype.piFinset (fun _ : X.TT => Finset.range (X.Jn K + 1)),
        X.kF K R (fun s => A s - j s) (fun s => B s - j s) *
          ∏ s, ((dimHar X.m (A s - j s) (B s - j s) : ℝ) / ((dimPol X.m (A s) : ℝ) * dimPol X.m (B s))) ≤
      X.kx K R A B := by sorry
