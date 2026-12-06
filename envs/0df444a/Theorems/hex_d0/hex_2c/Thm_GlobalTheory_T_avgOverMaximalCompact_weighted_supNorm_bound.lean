-- Prove2me | Theorems.hex_d0.hex_2c.Thm_GlobalTheory_T_avgOverMaximalCompact_weighted_supNorm_bound
-- name    : GlobalTheory.T.avgOverMaximalCompact_weighted_supNorm_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:47:18.460578+00:00
-- url     : https://prove2.me/theorems/d02c3f11-2ebe-5428-b3dc-6e6c670bb541
-- title:
--   T: avg Over Maximal Compact weighted sup Norm bound
-- statement:
--   The T construction uses the avg Over Maximal Compact weighted sup Norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AvgOverMaximalCompactWeightedSupNormBoundStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AvgOverMaximalCompactWeightedSupNormBoundStatement.lean#L10-L11

import Mathlib
import Definitions.hex_19.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgOverMaximalCompactWeightedSupNormBound
import Mathlib
import Definitions.hex_e0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStabEmpty
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_4a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AvgOverMaximalCompactWeightedSupNormBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.avgOverMaximalCompact_weighted_supNorm_bound : ∀ {D : D7} (θ : InfFam D), IsInfFam θ → ∀ (N : GlobalTheory.Grid.Node D) (τ : D.what₂.Tau) (e : Formalism.REAL.KG (N.M.ε τ) → ℂ), Continuous e → ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : GA D N.V → ℂ) (B : ℝ), (∀ g, ‖f g‖ * GlobalTheory.Grow.quotHeight N.V g ^ a ≤ B) → ∀ g, ‖GlobalTheory.KFinCuspApprox.avgN θ N τ e f g‖ * GlobalTheory.Grow.quotHeight N.V g ^ a ≤ C * B := by sorry
