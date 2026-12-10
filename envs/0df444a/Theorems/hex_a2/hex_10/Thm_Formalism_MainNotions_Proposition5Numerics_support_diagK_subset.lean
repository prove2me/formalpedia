-- Prove2me | Theorems.hex_a2.hex_10.Thm_Formalism_MainNotions_Proposition5Numerics_support_diagK_subset
-- name    : Formalism.MainNotions.Proposition5Numerics.support_diagK_subset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:46:02.949604+00:00
-- url     : https://prove2.me/theorems/a210ad84-a196-552e-9078-c1e9fa508e6a
-- title:
--   Proposition5 Numerics: support diag K subset
-- statement:
--   The Proposition5 Numerics construction uses the support diag K subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickVal.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickVal.lean#L11-L16

import Definitions.hex_26.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickLem
import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.Proposition5Numerics.support_diagK_subset {σ Kf : Type} [Field Kf] (g : (σ →₀ ℕ) → Kf) (F : MvPolynomial σ Kf) :
    (diagK g F).support ⊆ F.support := by sorry
