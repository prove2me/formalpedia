-- Prove2me | Theorems.hex_82.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_X
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ycond_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:44:19.323783+00:00
-- url     : https://prove2.me/theorems/82ad490f-fec6-5825-ac55-13f32ea3515e
-- title:
--   Pf: ycond X
-- statement:
--   The Pf construction uses the ycond X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L158-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L158-L193

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.ycond_X (LL : ChainLetters N) (j : ℕ) (a : Fin N) (e : Fin r) :
    (X (a, e) : MvPolynomial (Fin N × Fin r) K) ∈ YCond K (r := r) LL j ((vWt LL j a : ℤ) : WithTop ℤ) := by sorry
