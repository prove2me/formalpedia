-- Prove2me | Theorems.hex_8e.hex_ba.Thm_GlobalTheory_BK_GcdCore_coeff_norm_le_one_eisensteinPolynomialPowPlusPrime
-- name    : GlobalTheory.BK.GcdCore.coeff_norm_le_one_eisensteinPolynomialPowPlusPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:06.520638+00:00
-- url     : https://prove2.me/theorems/8ebae66c-9381-514c-b89d-3c3ac2f71da9
-- title:
--   Gcd Core: coeff norm le one eisenstein Polynomial Pow Plus Prime
-- statement:
--   The Gcd Core construction uses the coeff norm le one eisenstein Polynomial Pow Plus Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneMemOfFrobeniusLinkedBoundedSeriesIdeals.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneMemOfFrobeniusLinkedBoundedSeriesIdeals.lean#L41-L47

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_a8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveGeneratorBoundedMultipleSetStatement
import Definitions.hex_19.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycleStatement
import Definitions.hex_b2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralInversePowerSeriesOfUnitConstantCoStatement
import Definitions.hex_1d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneMemOfFrobeniusLinkedBoundedSeriesIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.GcdCore
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.GcdCore.coeff_norm_le_one_eisensteinPolynomialPowPlusPrime (l e : ℕ) (hl : ‖(l : K)‖ < 1) : ∀ n, ‖coeff n (E K l e)‖ ≤ 1 := by sorry
