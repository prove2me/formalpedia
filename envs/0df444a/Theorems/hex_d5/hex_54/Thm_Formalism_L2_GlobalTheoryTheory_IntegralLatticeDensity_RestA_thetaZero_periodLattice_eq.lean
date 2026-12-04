-- Prove2me | Theorems.hex_d5.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_thetaZero_periodLattice_eq
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.thetaZero_periodLattice_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:16:41.556143+00:00
-- url     : https://prove2.me/theorems/d554fa9c-e961-5c9e-83a5-bdc01f4d4f97
-- title:
--   Rest A: theta Zero period Lattice eq
-- statement:
--   The Rest A construction uses the theta Zero period Lattice eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ExistsTorsionPointOfLattice.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ExistsTorsionPointOfLattice.lean#L61-L64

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
import Theorems.hex_17.hex_06.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_thetaZero_periodLattice_eq
import Theorems.hex_cd.hex_ef.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_thetaZero_periodLattice_eq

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.thetaZero_periodLattice_eq (L : PeriodPair) (t : ℂ) : GL3Theta.th0 L.lattice.toAddSubgroup t = Formalism.L2.Th1.F.th0 L t := by sorry
