-- Prove2me | Theorems.hex_50.hex_22.Thm_Formalism_L2_Th1_F2_lambda_of_lattice_holds
-- name    : Formalism.L2.Th1.F2.lambda_of_lattice_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:44:38.34296+00:00
-- url     : https://prove2.me/theorems/50223c46-7a6a-5a67-b712-98eaaf1eec4a
-- title:
--   F2: lambda of lattice holds
-- statement:
--   The F2 construction uses the lambda of lattice holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/LambdaConjLatticeUniform.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/LambdaConjLatticeUniform.lean#L16-L19

import Definitions.hex_0d.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjLat0
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqInvHolds
import Definitions.hex_52.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_Status
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5

theorem Formalism.L2.Th1.F2.lambda_of_lattice_holds : LamOfLat := by sorry
