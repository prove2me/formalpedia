-- Prove2me | Theorems.hex_ce.hex_ce.Thm_PsiCondAllPf_approxE
-- name    : PsiCondAllPf.approxE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:55.066297+00:00
-- url     : https://prove2.me/theorems/cecebab1-e3e4-5128-9201-7127f9eabef3
-- title:
--   Psi Cond All Pf: approx E
-- statement:
--   The Psi Cond All Pf construction uses the approx E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L74-L85

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf

theorem PsiCondAllPf.approxE (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (b : E ⊗[F] Af F) : ∃ x : E, b - Formalism.UG.inclE (F := F) (Af F) x ∈ IntAf F E := by sorry
