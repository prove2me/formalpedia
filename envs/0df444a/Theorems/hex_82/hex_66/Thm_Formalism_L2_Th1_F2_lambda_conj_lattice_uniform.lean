-- Prove2me | Theorems.hex_82.hex_66.Thm_Formalism_L2_Th1_F2_lambda_conj_lattice_uniform
-- name    : Formalism.L2.Th1.F2.lambda_conj_lattice_uniform
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:50:57.634254+00:00
-- url     : https://prove2.me/theorems/82668c26-2fc0-45da-9d0c-ac00ba0a524e
-- title:
--   F2: lambda conj lattice uniform
-- statement:
--   The F2 construction uses the lambda conj lattice uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/LambdaConjLatticeUniform.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/LambdaConjLatticeUniform.lean#L44-L44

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
variable [Fact _root_.Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.CMConjSetF]

theorem Formalism.L2.Th1.F2.lambda_conj_lattice_uniform : LamConjLat0 := by sorry
