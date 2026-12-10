-- Prove2me | Theorems.hex_b1.hex_f1.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_denom
-- name    : Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO.denom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:30:58.431322+00:00
-- url     : https://prove2.me/theorems/b1f11ed7-e3cb-5500-865f-c0f81fd4944a
-- title:
--   SO: denom
-- statement:
--   The SO construction uses the denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdOKP.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdOKP.lean#L59-L71

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_8f.hex_77.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Family
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)

theorem Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO.denom (E K : Type*) [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type*} [Fintype ι] (f : ι → E →+ K) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∀ x : 𝓞 E, IsIntegral ℤ ((m : K) * f i (x : E)) := by sorry
