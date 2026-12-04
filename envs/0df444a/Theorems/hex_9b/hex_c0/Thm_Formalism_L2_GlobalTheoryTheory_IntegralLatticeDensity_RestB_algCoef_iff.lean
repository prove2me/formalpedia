-- Prove2me | Theorems.hex_9b.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_algCoef_iff
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.algCoef_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:09.767482+00:00
-- url     : https://prove2.me/theorems/9bc031ad-d222-55b5-aebd-678b4cb582e1
-- title:
--   Rest B: alg Coef iff
-- statement:
--   The Rest B construction uses the alg Coef iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L33-L34

import Mathlib
import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.algCoef_iff (G : VC D N N' → ℂ) :
    AlgCoef D G ↔ ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ CoefIn D G M := by sorry
