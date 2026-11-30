-- Prove2me | Theorems.hex_b7.hex_08.Thm_psi_conductor_all_places
-- name    : psi_conductor_all_places
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:24:36.927477+00:00
-- url     : https://prove2.me/theorems/b708601d-1392-54c7-9fd7-4668e2850012
-- title:
--   psi conductor all places: psi conductor all places
-- statement:
--   The psi conductor all places construction uses the psi conductor all places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L239-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L239-L257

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

theorem psi_conductor_all_places : Formalism.L2.SG.Pf.PsiCondAll := by sorry
