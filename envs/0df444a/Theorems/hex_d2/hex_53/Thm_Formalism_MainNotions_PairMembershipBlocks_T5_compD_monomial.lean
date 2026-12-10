-- Prove2me | Theorems.hex_d2.hex_53.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_compD_monomial
-- name    : Formalism.MainNotions.PairMembershipBlocks.T5.compD_monomial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:34:21.156482+00:00
-- url     : https://prove2.me/theorems/d253c2bc-8b23-5b3e-9b45-a6bce71979e3
-- title:
--   T5: comp D monomial
-- statement:
--   The T5 construction uses the comp D monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L48-L56

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]

theorem Formalism.MainNotions.PairMembershipBlocks.T5.compD_monomial {ι : Type} {s : ℕ} (d : ι → ℕ) (mo : ι × Fin s →₀ ℕ) (c : Kf) :
    compD d (monomial mo c) = if (∀ x, multideg mo x = d x) then monomial mo c else 0 := by sorry
