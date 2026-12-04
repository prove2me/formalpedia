-- Prove2me | Theorems.hex_74.hex_d9.Thm_GlobalTheory_SplitTorus_mem_lie_conj
-- name    : GlobalTheory.SplitTorus.mem_lie_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:08.514284+00:00
-- url     : https://prove2.me/theorems/74d99844-d0f7-5b69-986a-4bf59facc3d8
-- title:
--   Split Torus: mem lie conj
-- statement:
--   The Split Torus construction uses the mem lie conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L85-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L85-L99

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.SplitTorus.mem_lie_conj {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (d : Fin n → ℂ)
    (hd : ∀ a b, (star (d a) + d b) * (Pᴴ * Jm ε * P) a b = 0) :
    P * diagonal d * P⁻¹ ∈ GlobalTheory.SmoothGlob.lieSet ε := by sorry
