-- Prove2me | Theorems.hex_69.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_is_theta_at_torsion_point
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.is_theta_at_torsion_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:06.008837+00:00
-- url     : https://prove2.me/theorems/6957bf7d-61d9-5804-af58-4d073ccf099e
-- title:
--   Rest A: is theta at torsion point
-- statement:
--   The Rest A construction uses the is theta at torsion point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ExistsTorsionPointOfLattice.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ExistsTorsionPointOfLattice.lean#L75-L84

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical Formalism.MainNotions
open Formalism.L2.Th1 (F2.IsLat F2.HasCM)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.is_theta_at_torsion_point (D : D7) (Λ : AddSubgroup ℂ) (hL : F2.IsLat Λ) (hCM : F2.HasCM D.host.d Λ) (t0 : ℂ)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D Λ t0) : GL3Theta.IsTheta0 D.host.d Λ (GL3Theta.th0 Λ t0) := by sorry
