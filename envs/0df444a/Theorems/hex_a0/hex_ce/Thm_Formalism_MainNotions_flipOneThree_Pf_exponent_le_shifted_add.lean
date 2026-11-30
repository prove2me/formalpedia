-- Prove2me | Theorems.hex_a0.hex_ce.Thm_Formalism_MainNotions_flipOneThree_Pf_exponent_le_shifted_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.exponent_le_shifted_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:23.223454+00:00
-- url     : https://prove2.me/theorems/a0ce5bdb-6832-5a1b-9da0-4d0fee888745
-- title:
--   Pf: exponent le shifted add
-- statement:
--   The Pf construction uses the exponent le shifted add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L106-L115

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

theorem Formalism.MainNotions.flipOneThree.Pf.exponent_le_shifted_add {n' : ℕ} {TT : Finset (Fin n')} (B j : TT → ℕ) (J : ℕ) (hj : ∀ s, j s ≤ J) (s : Fin n') :
    (ex B s : ℝ) ≤ (ex (fun s => B s - j s) s : ℝ) + J := by sorry
