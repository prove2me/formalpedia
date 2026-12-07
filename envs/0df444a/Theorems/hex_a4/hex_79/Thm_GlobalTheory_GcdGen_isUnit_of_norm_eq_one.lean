-- Prove2me | Theorems.hex_a4.hex_79.Thm_GlobalTheory_GcdGen_isUnit_of_norm_eq_one
-- name    : GlobalTheory.GcdGen.isUnit_of_norm_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:26.780846+00:00
-- url     : https://prove2.me/theorems/a479fa8a-a69e-5bc6-8adc-f909341f74bd
-- title:
--   Gcd Gen: is Unit of norm eq one
-- statement:
--   The Gcd Gen construction uses the is Unit of norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimitiveGeneratorBoundedMultipleSet.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimitiveGeneratorBoundedMultipleSet.lean#L70-L74

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_07.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveGeneratorBoundedMultipleSet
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
open GlobalTheory GlobalTheory.GcdGen
variable {K : Type} [NormedField K] [IsUltrametricDist K]
local notation "𝒪" => Valuation.valuationSubring (NormedField.valuation (K := K))

theorem GlobalTheory.GcdGen.isUnit_of_norm_eq_one (x : 𝒪) (hx : ‖(x : K)‖ = 1) : IsUnit x := by sorry
