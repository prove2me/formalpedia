-- Prove2me | Theorems.hex_71.hex_29.Thm_Formalism_L2_Th1_F2_lattice_ideal_conj_holds
-- name    : Formalism.L2.Th1.F2.lattice_ideal_conj_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:45:31.234784+00:00
-- url     : https://prove2.me/theorems/71296884-1d1d-5e68-a0b8-9bf2acbb3d1e
-- title:
--   F2: lattice ideal conj holds
-- statement:
--   The F2 construction uses the lattice ideal conj holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/LambdaConjLatticeUniform.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/LambdaConjLatticeUniform.lean#L22-L41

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

theorem Formalism.L2.Th1.F2.lattice_ideal_conj_holds : LatIConj := by sorry
