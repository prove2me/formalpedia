-- Prove2me | Theorems.hex_a5.hex_a6.Thm_Formalism_MainNotions_LeviCoordinates_cu_cst_repro
-- name    : Formalism.MainNotions.LeviCoordinates.cu_cst_repro
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:30:30.187144+00:00
-- url     : https://prove2.me/theorems/a5a642a6-e5bd-423c-ba68-f65fceab527e
-- title:
--   Levi Coordinates: cu cst repro
-- statement:
--   The Levi Coordinates construction uses the cu cst repro property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L81-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L81-L98

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf

theorem Formalism.MainNotions.LeviCoordinates.cu_cst_repro (X : CData) (ν : Measure X.I.GA) [IsFiniteMeasure ν] (f : X.I.GA → ℂ) (x : X.I.GA)
    (hint : Integrable (fun p : X.I.GA × X.I.GA => f (p.1 * x * p.2) * X.φ p.2) (ν.prod (cu_mu X)))
    (hrep : ∀ᵐ m ∂ν, f (m * x) = ∫ g, f (m * x * g) * X.φ g ∂(cu_mu X)) :
    Integrable (fun g => cu_cst X ν f (x * g) * X.φ g) (cu_mu X) ∧
      cu_cst X ν f x = ∫ g, cu_cst X ν f (x * g) * X.φ g ∂(cu_mu X) := by sorry
