-- Prove2me | Theorems.hex_d0.hex_60.Thm_PI_OmLocU_oEv_eq_span
-- name    : PI.OmLocU.oEv_eq_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:46:57.048333+00:00
-- url     : https://prove2.me/theorems/d0605a81-2889-52d1-b073-c2337f60748f
-- title:
--   Om Loc U: o Ev eq span
-- statement:
--   The Om Loc U construction uses the o Ev eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/IsCompactSpanRange.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/IsCompactSpanRange.lean#L34-L52

import Mathlib
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_c1.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementA
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem PI.OmLocU.oEv_eq_span : OEv (E := E) v = ((Submodule.span (v.adicCompletionIntegers F)
    (Set.range (fun i => inclR (F := F) (Fv F v) ((RingOfIntegers.basis E i : 𝓞 E) : E)))) :
      Set (Fv F v ⊗[F] E)) := by sorry
